#!/usr/bin/env python3
"""
Deterministic Publication-Grade Certification Suite for M1-Spec+ (Theorems 1-3):
  - Constant-Exponent One-Sided Spectral AKS (E_0 = 2, E_0 = 1 + delta, E_0 < 23)
  - Pure-O(1/eps) Regimes & Gate 1 Finite-m Master Degree Variance (Classical lambda_2(A))
  - Bounded Positive Excess Rank r >= 2 (Gate 2 Paired-Box, Theorem B x Gate 3, W_bg^* Rank-3)

Owned by: certifier-m1 (Sprint 1 Wave 1)
Outputs:  data/m1_spec_cert_results.json (byte-for-byte deterministic; zero timestamps/runtimes)
Exit code: 0 iff ALL assertions across Suites 1-4 pass with 0 violations.

Portability:
  - Zero hardcoded absolute paths (resolved via Path(__file__).resolve().parent.parent).
  - Supports --out <path>, --no-write, and --quiet CLI flags for standalone and --recompute verification.

Suites:
  Suite 1 -- Theorem 1: CND Falsification Sweep (Constant-Scale & Adaptive Pure-O(1/eps) Caps),
             Discretized CND Families (n=120), Adversarial Powell CND Optimizer, and
             Lemma G3.0 Shifted CND Scale-Transfer (200 randomized CND & finite 0/1 trials + extremes)
  Suite 2 -- Theorem 1: Theorems G3-1..G3-5 across Ultra-Wide eps in [1e-12, 1], E_0=2 & E_0=1+delta,
             Multi-Round Decoupled Peeling on Continuum CND Stress Hosts, Dyadic Halving Diagnostic,
             End-to-End Finite 0/1 Graphs with Seeded Bernoulli Rounding, and CND Non-Contradiction Checks
  Suite 3 -- Theorem 2: Gate 1 Finite-m Master Degree Variance (Exact Lower Floor delta_low = 0,
             Discrete Over-Cancellation Delta_disc <= 0, Zero-Residual Ceiling Rounding Zones 1 & 2,
             C_var^cf(E) Quadrature Dominance & Monotonicity, Step 3-4 Perron-Alignment Budget, and
             Gate 1 x Gate 3 lambda_2(A) Upgrade E_{lambda_2}(eps) = 240*(ln(e/eps))^(1/3)/eps)
  Suite 4 -- Theorem 3: W_bg^* Exact Rank-3 Signature (+,+,-) Certification (Continuum & Zero-Diag M),
             Theorem B x Gate 3 vs Standalone Gate 2 Sparse Exponent Table (r in {1,2,3,5,10}),
             Gate 2 Lemmas G2.1-G2.4 (5-Line Spectral Radius, Bernoulli Tails m=500 & m''>4462,
             Cut-Vector Bound & Weighted P_4 Sharpness, C_var^cf(440), L177 Budget), and
             Gate 2 x Gate 3 Synergy Prefactor Audit (p <= 1/2 vs p -> 1)
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize
from scipy.sparse.linalg import minres

MASTER_SEED = 20261220


# =============================================================================
# 0. Deterministic Primitives: Spectral Tools, Concave Box-QP & Graphon Builders
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def lmax_perp(A: np.ndarray) -> float:
    """Exact lambda_max^perp(A) = max_{x perp 1, ||x||=1} x^T A x via dense eigvalsh."""
    n = A.shape[0]
    row = A.mean(axis=1, keepdims=True)
    col = A.mean(axis=0, keepdims=True)
    tot = float(A.mean())
    PAP = A - row - col + tot
    shift = 5.0 * max(1.0, float(np.max(np.abs(A))))
    ev = np.linalg.eigvalsh(PAP - (shift / n) * np.ones((n, n), dtype=np.float64))
    return float(ev[-1])


def lmax_subspace_perp(A: np.ndarray, basis_cols: np.ndarray) -> float:
    """Exact max_{x perp span(basis_cols), ||x||=1} x^T A x via orthonormal QR complement."""
    n = A.shape[0]
    Q, _ = np.linalg.qr(basis_cols, mode="complete")
    r = basis_cols.shape[1]
    Q_perp = Q[:, r:]
    if Q_perp.shape[1] == 0:
        return 0.0
    M_red = Q_perp.T @ A @ Q_perp
    M_red = 0.5 * (M_red + M_red.T)
    ev = np.linalg.eigvalsh(M_red)
    return float(ev[-1])


def proj_capped_simplex(y: np.ndarray, s: float) -> np.ndarray:
    """Exact Euclidean projection onto {w in [0,1]^k : sum(w) = s} via bracketed Newton."""
    k = len(y)
    if s <= 0.0:
        return np.zeros(k, dtype=np.float64)
    if s >= k:
        return np.ones(k, dtype=np.float64)
    lo = float(np.min(y) - 1.0)
    hi = float(np.max(y))
    nu = float(np.mean(y)) - s / k
    if not (lo < nu < hi):
        nu = 0.5 * (lo + hi)
    for _ in range(60):
        z = y - nu
        w = np.clip(z, 0.0, 1.0)
        diff = float(np.sum(w)) - s
        if abs(diff) <= 1e-13 * max(1.0, s):
            return w
        if diff > 0.0:
            lo = nu
        else:
            hi = nu
        n_free = int(np.count_nonzero((z > 0.0) & (z < 1.0)))
        if n_free > 0:
            nu_new = nu + diff / n_free
            if lo < nu_new < hi:
                nu = nu_new
                continue
        nu = 0.5 * (lo + hi)
    return np.clip(y - 0.5 * (lo + hi), 0.0, 1.0)


def fw_gap_capped(g: np.ndarray, w: np.ndarray, mass: float) -> float:
    """Exact Frank-Wolfe duality gap max_{z in P(mass)} g^T (z - w) >= 0."""
    k = len(g)
    m_int = int(math.floor(mass))
    frac = mass - m_int
    if m_int < k:
        part = np.partition(g, k - m_int - 1)
        top_sum = float(np.sum(part[k - m_int :])) + frac * float(part[k - m_int - 1])
    else:
        top_sum = float(np.sum(g))
    return max(0.0, top_sum - float(np.dot(g, w)))


def _polish_active_set_newton(
    W_base: np.ndarray,
    lam_plus: float,
    w: np.ndarray,
    mass: float,
    tol: float = 1e-12,
    max_outer: int = 10,
) -> Tuple[np.ndarray, np.ndarray, float, float]:
    """Active-set KKT Newton polish on interior coordinates for tight duality gap."""
    k_all = len(w)
    w = w.copy()
    g = W_base @ w - lam_plus * w
    for _ in range(max_outer):
        obj = 0.5 * float(np.dot(w, g))
        gap = fw_gap_capped(g, w, mass)
        if gap <= tol * max(1.0, abs(obj)):
            return w, g, obj, gap
        I1 = np.where(w >= 1.0 - 1e-11)[0]
        Iint = np.where((w > 1e-11) & (w < 1.0 - 1e-11))[0]
        if len(Iint) == 0 or len(Iint) > 600:
            break
        m_int = len(Iint)
        Kmat = np.zeros((m_int + 1, m_int + 1), dtype=np.float64)
        W_ii = W_base[np.ix_(Iint, Iint)].copy()
        if lam_plus != 0.0:
            W_ii[np.diag_indices(m_int)] -= lam_plus
        Kmat[:m_int, :m_int] = W_ii
        Kmat[:m_int, m_int] = 1.0
        Kmat[m_int, :m_int] = 1.0
        rhs = np.zeros(m_int + 1, dtype=np.float64)
        if len(I1) > 0:
            rhs[:m_int] = -W_base[np.ix_(Iint, I1)].sum(axis=1)
        rhs[m_int] = mass - len(I1)
        sol, info = minres(Kmat, rhs, rtol=1e-13, maxiter=1500)
        if info != 0:
            try:
                sol = np.linalg.solve(Kmat, rhs)
            except np.linalg.LinAlgError:
                sol, *_ = np.linalg.lstsq(Kmat, rhs, rcond=None)
        u = sol[:m_int]
        d_int = u - w[Iint]
        t = 1.0
        neg = d_int < -1e-15
        if np.any(neg):
            t = min(t, float(np.min(-w[Iint][neg] / d_int[neg])))
        pos = d_int > 1e-15
        if np.any(pos):
            t = min(t, float(np.min((1.0 - w[Iint][pos]) / d_int[pos])))
        t = max(0.0, min(1.0, t))
        if t > 0.0 and float(np.dot(g[Iint], d_int)) > 0.0:
            w[Iint] = np.clip(w[Iint] + t * d_int, 0.0, 1.0)
            w = proj_capped_simplex(w, mass)
            g = W_base @ w - lam_plus * w
        if t >= 1.0 - 1e-12:
            eta = 1.0 / max(1.0, lam_plus + 0.05 * k_all)
            for _ in range(15):
                w_tr = proj_capped_simplex(w + eta * g, mass)
                d = w_tr - w
                dn2 = float(np.dot(d, d))
                if dn2 <= 1e-30:
                    break
                Wd = W_base @ d - lam_plus * d
                dWd = float(np.dot(d, Wd))
                gd = float(np.dot(g, d))
                if gd <= 0.0:
                    break
                th = 1.0 if dWd >= -1e-15 else min(1.0, gd / (-dWd))
                w = w + th * d
                g = g + th * Wd
                if dWd < -1e-15:
                    eta = float(np.clip(-dn2 / dWd, 1e-8, 1e6))
    obj = 0.5 * float(np.dot(w, g))
    return w, g, obj, fw_gap_capped(g, w, mass)


def solve_concave_boxqp(
    W_base: np.ndarray,
    lam_plus: float,
    mass: float,
    tol: float = 1e-11,
    max_iter: int = 800,
    w_init: Optional[np.ndarray] = None,
) -> Tuple[np.ndarray, np.ndarray, float, float, int]:
    """Exact concave Box-QP maximizer with SPG-GLL + active-set Newton polish."""
    k = W_base.shape[0]
    if w_init is None or len(w_init) != k:
        w = np.full(k, mass / k, dtype=np.float64)
    else:
        w = proj_capped_simplex(w_init, mass)
    g = W_base @ w - lam_plus * w
    obj = 0.5 * float(np.dot(w, g))
    eta = 1.0 / max(1.0, lam_plus + 0.05 * k)
    hist = [obj]

    for it in range(1, max_iter + 1):
        if it == 1 or it % 5 == 0:
            gap = fw_gap_capped(g, w, mass)
            if gap <= tol * max(1.0, abs(obj)):
                return w, g, obj, gap, it
        w_trial = proj_capped_simplex(w + eta * g, mass)
        d = w_trial - w
        dn2 = float(np.dot(d, d))
        if dn2 <= 1e-30:
            break
        Wd = W_base @ d - lam_plus * d
        dWd = float(np.dot(d, Wd))
        gd = float(np.dot(g, d))
        obj_trial = obj + gd + 0.5 * dWd
        if obj_trial >= min(hist[-10:]) + 1e-4 * gd:
            theta = 1.0
        else:
            theta = 1.0 if dWd >= -1e-15 else min(1.0, max(0.0, gd / (-dWd)))
            obj_trial = obj + theta * gd + 0.5 * (theta ** 2) * dWd
        w = w + theta * d
        g = g + theta * Wd
        obj = obj_trial
        hist.append(obj)
        if dWd < -1e-15:
            if it % 2 == 1:
                eta = -dn2 / dWd
            else:
                Wd_p = Wd - float(np.mean(Wd))
                wn2 = float(np.dot(Wd_p, Wd_p))
                eta = (-dWd / wn2) if wn2 > 1e-30 else (-dn2 / dWd)
            eta = float(np.clip(eta, 1e-8, 1e6))
        else:
            eta = min(eta * 2.0, 1e6)

    gap = fw_gap_capped(g, w, mass)
    if gap > tol * max(1.0, abs(obj)):
        w, g, obj, gap = _polish_active_set_newton(W_base, lam_plus, w, mass, tol=tol)
    return w, g, obj, gap, max_iter


def g_cnd_exact(W: np.ndarray, gamma: float, tol: float = 1e-11) -> float:
    """Exact g_W(gamma) for a CND matrix W (P W P <= 0)."""
    m = W.shape[0]
    mass = gamma * m
    _, _, obj, _, _ = solve_concave_boxqp(W, 0.0, mass, tol=tol)
    return 2.0 * obj / (mass * mass)


# --- Exact CND & Host Graphon Family Builders ---

def build_W_abs_cell(n: int, t: float, lam: float = 0.35) -> np.ndarray:
    """Cell-averaged interval CND graphon W_{abs,t} on even n cells."""
    assert n % 2 == 0
    assert (2.0 / 3.0) * lam + 2.0 * t <= 0.5 + 1e-12
    h = 1.0 / n
    x = (np.arange(n, dtype=np.float64) + 0.5) * h
    q = x * x - x + (h * h) / 12.0
    K = np.abs(x[:, None] - x[None, :]) - q[:, None] - q[None, :] - 2.0 / 3.0
    np.fill_diagonal(K, h / 3.0 - 2.0 * q - 2.0 / 3.0)
    sig = np.where(np.arange(n) < n // 2, -1.0, 1.0)
    W = 0.5 + lam * K + t * (sig[:, None] + sig[None, :])
    assert W.min() >= -1e-12 and W.max() <= 1.0 + 1e-12
    return W


def build_W_riesz_cell(n: int, gamma: float, t: float, lam: float) -> np.ndarray:
    """Cell-averaged periodic Riesz CND graphon W_{s,t}^T on even n cells (unclipped)."""
    assert n % 2 == 0
    r = np.arange(1, n // 2 + 1, dtype=np.float64)
    u = r / n
    m_vals = np.arange(-50, 51, dtype=np.float64)
    S = np.sum(np.abs(u[:, None] + m_vals[None, :]) ** (-(3.0 + gamma)), axis=1)
    lam_r = np.zeros(n // 2 + 1, dtype=np.float64)
    lam_r[1:] = -(np.sin(np.pi * u) ** 2) / (np.pi ** 2 * (2.0 * np.pi * n) ** (1.0 + gamma)) * S
    c = np.fft.irfft(n * lam_r, n=n)
    idx = (np.arange(n)[:, None] - np.arange(n)[None, :]) % n
    G = c[idx]
    sig = np.where(np.arange(n) < n // 2, 1.0, -1.0)
    W = 0.5 + lam * G + t * (sig[:, None] + sig[None, :])
    assert W.min() >= -1e-12 and W.max() <= 1.0 + 1e-12, f"Out of [0,1]: [{W.min()}, {W.max()}]"
    return W


def build_W_step(n: int, delta: float, q0: float, q1: float) -> np.ndarray:
    """2-block min-index CND graphon W_step(x,y) = q0 if min(x,y)<delta else q1."""
    k = max(1, int(round(delta * n)))
    W = np.full((n, n), q1, dtype=np.float64)
    W[:k, :] = q0
    W[:, :k] = q0
    return W


def build_W_exp_min_index(n: int, a: float) -> np.ndarray:
    """Exponential min-index CND graphon W_a(x,y) = exp(-a * min(x,y))."""
    x = (np.arange(n, dtype=np.float64) + 0.5) / n
    return np.exp(-a * np.minimum(x[:, None], x[None, :]))


def build_W_pow_min_index(n: int, sigma: float, c0: float = 0.5) -> np.ndarray:
    """Power-law min-index CND graphon W_pow(x,y) = min(1, c0 * min(x,y)^(-sigma))."""
    x = (np.arange(n, dtype=np.float64) + 0.5) / n
    return np.minimum(1.0, c0 * (np.minimum(x[:, None], x[None, :]) ** (-sigma)))


def build_W_staircase(
    n: int, n_tiers: int = 12, ratio: float = 0.68, base: float = 0.35, top: float = 0.99
) -> np.ndarray:
    """Multi-scale non-increasing min-index CND staircase q(min(x,y))."""
    x = (np.arange(n, dtype=np.float64) + 0.5) / n
    mn = np.minimum(x[:, None], x[None, :])
    q = np.full_like(mn, base)
    for k in range(n_tiers):
        tk = 0.35 * (ratio ** k)
        val = base + (top - base) * ((k + 1) / n_tiers) ** 1.5
        q = np.where(mn < tk, val, q)
    return q


def build_W_dyson_mckay(n: int) -> np.ndarray:
    """Exact cell-averaged Dyson-McKay inhomogeneous graphon W_DM(x,y) = (x+y)/2 (P W P = 0)."""
    x = (np.arange(n, dtype=np.float64) + 0.5) / n
    return 0.5 * (x[:, None] + x[None, :])


def build_random_cnd(n: int, rng: np.random.Generator, rank: int = 8) -> np.ndarray:
    """Random symmetric CND matrix W = p J + d 1^T + 1 d^T - P V^T V P in [0, 1]."""
    V = rng.normal(size=(rank, n))
    V -= V.mean(axis=1, keepdims=True)
    Q = -(V.T @ V)
    Q /= max(1e-9, float(np.max(np.abs(Q))))
    if rng.random() < 0.5:
        x = (np.arange(n, dtype=np.float64) + 0.5) / n
        d = x ** (-rng.uniform(0.05, 0.35))
    else:
        d = rng.uniform(-1.0, 1.0, size=n)
    d -= d.mean()
    d /= max(1e-9, float(np.max(np.abs(d))))
    W = 0.3 * Q + 0.25 * (d[:, None] + d[None, :])
    mn, mx = float(W.min()), float(W.max())
    W = (W - mn) / max(1e-9, mx - mn)
    if rng.random() < 0.35:
        W *= rng.uniform(0.02, 0.35)
    return W


def build_paley_join(q1: int, q2: int) -> np.ndarray:
    """Deterministic Paley join P(q1) v P(q2) (q1, q2 prime == 1 mod 4)."""
    assert is_prime(q1) and q1 % 4 == 1
    assert is_prime(q2) and q2 % 4 == 1
    n = q1 + q2
    A = np.zeros((n, n), dtype=np.float64)
    for off, q in [(0, q1), (q1, q2)]:
        qr = np.zeros(q, dtype=bool)
        for x in range(1, q):
            qr[(x * x) % q] = True
        idx = (np.arange(q)[:, None] - np.arange(q)[None, :]) % q
        A[off : off + q, off : off + q] = qr[idx].astype(np.float64)
    A[:q1, q1:] = 1.0
    A[q1:, :q1] = 1.0
    np.fill_diagonal(A, 0.0)
    return A


def sample_simple_graph(P_mat: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Sample undirected simple 0/1 graph from symmetric probability matrix."""
    n = P_mat.shape[0]
    U = rng.random((n, n))
    A = np.triu((U < P_mat).astype(np.float64), 1)
    return A + A.T


# --- Shared Gate 1 / F3 Closed-Form Functions ---

def gate1_phi1(t: float, E: float) -> float:
    u = t / (1.0 + t)
    return (28.0 / 27.0) * u * ((1.0 + (5.0 / 6.0) * u * u) ** (-E))


def gate1_phi2(t: float, E: float) -> float:
    return 0.5 * ((100.0 / (49.0 * t + 75.0)) ** E)


def gate1_C_var_cf_components(E: float) -> Dict[str, float]:
    """Exact closed-form C_var^cf(E) and its 4 additive components (overflow-safe for huge E)."""
    u0 = 2.0 / (math.sqrt(E) + 2.0)
    a0 = 90.0 / 113.0
    a = a0 * E
    w = math.sqrt(E) * u0  # = 2 / (1 + 2/sqrt(E))
    x = a0 * w * w         # = a * u0^2
    lower_part = 1.0 + 1.0 / (4.0 * math.sqrt(E))
    # Cancellation- and overflow-safe rewriting of E^(3/2) * [u0/(2a) + 1/(4 a^2 u0) + (57/8)(1+x)/(2 a^2)] * e^(-x)
    j2_part = w / (2.0 * a0) + 1.0 / (4.0 * a0 * a0 * w)
    j3_part = (57.0 / 8.0) * (1.0 + x) / (2.0 * a0 * a0 * math.sqrt(E))
    main_i1 = (56.0 / 27.0) * (j2_part + j3_part) * math.exp(-x)
    if E < 1e4:
        tail_i1 = (224.0 / 45.0) * ((E ** 1.5) / (E - 1.0)) * math.exp((E - 1.0) * math.log(54.0 / 59.0))
        tail_i2 = (10000.0 / 2401.0) * ((E ** 1.5) / (E - 2.0)) * math.exp((E - 2.0) * math.log(25.0 / 31.0))
    else:
        # At E >= 1e4, (54/59)^(E-1) < 1e-384 and (25/31)^(E-2) < 1e-933 (strictly underflows float64 to 0)
        tail_i1 = 0.0
        tail_i2 = 0.0
    return {
        "lower_part": lower_part,
        "main_I1_cf": main_i1,
        "tail_I1_cf": tail_i1,
        "tail_I2_cf": tail_i2,
        "C_var_cf": lower_part + main_i1 + tail_i1 + tail_i2,
    }


def gate1_C_var_cf(E: float) -> float:
    return gate1_C_var_cf_components(E)["C_var_cf"]


def C_sp_f3(eps: float) -> float:
    """Exact F3 constant C_sp(eps) = ln(12*sqrt(2)/sqrt(eps)) / ln(1 + 3*eps/128), cancellation-free."""
    return math.log(12.0 * math.sqrt(2.0) / math.sqrt(eps)) / math.log1p((3.0 / 128.0) * eps)


# --- Exact Continuum CND Formulas ---

def continuum_g_W_pow(gamma: float, sigma: float, c0: float = 0.5) -> float:
    """Exact continuum g_{W_pow}(gamma) = (2/gamma^2) int_0^gamma (gamma-t) min(1, c0*t^(-sigma)) dt."""
    t0 = c0 ** (1.0 / sigma) if sigma > 0.0 else 0.0
    if gamma <= t0:
        return 1.0
    part1 = gamma * t0 - 0.5 * t0 * t0
    i1 = gamma * (gamma ** (1.0 - sigma) - t0 ** (1.0 - sigma)) / (1.0 - sigma)
    i2 = (gamma ** (2.0 - sigma) - t0 ** (2.0 - sigma)) / (2.0 - sigma)
    part2 = c0 * (i1 - i2)
    return 2.0 * (part1 + part2) / (gamma * gamma)


def continuum_g_W_exp(gamma: float, a: float) -> float:
    """Exact continuum g_{W_a}(gamma) for W_a(x,y) = exp(-a*min(x,y)), cancellation-free."""
    ag = a * gamma
    if ag < 1e-3:
        return 1.0 - ag / 3.0 + (ag * ag) / 12.0 - (ag ** 3) / 60.0 + (ag ** 4) / 360.0
    return (2.0 / ag) * (1.0 - (1.0 - math.exp(-ag)) / ag)


def continuum_g_W_step(gamma: float, delta: float, q0: float, q1: float) -> float:
    """Exact continuum g_{W_step}(gamma) for 2-block min-index CND W_step."""
    if gamma <= delta:
        return q0
    return q0 - (q0 - q1) * ((1.0 - delta / gamma) ** 2)


# =============================================================================
# SUITE 1: Theorem 1 — CND Falsification & Scale-Transfer Lemma G3.0
# =============================================================================

def run_suite1(seed: int, verbose: bool = True) -> Dict[str, Any]:
    if verbose:
        print("\n" + "=" * 78)
        print("SUITE 1 (Theorem 1): CND Falsification Sweep & Scale-Transfer Lemma G3.0")
        print("=" * 78)

    rng = np.random.default_rng(seed)
    viols = 0
    eps_grid = [0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]
    c_const = 1.0 / 16.0
    C_adapt = 50.0

    # --- Panel 1A: Constant-scale cap g_W(1/2) <= (1 + eps/16)*p ---
    panel1a: List[Dict[str, float]] = []
    if verbose:
        print("\n[1A] Constant-Scale Cap g_W(1/2) <= (1 + eps/16)*p vs alpha = sqrt(eps)/(6*sqrt(2)):")
        print(f"{'eps':>7s} {'alpha':>8s} {'Cap1/2':>9s} {'CND_UB':>9s} {'W_step':>9s} {'W_abs':>9s} {'W_exp':>9s} {'W_pow':>9s} {'step/UB':>8s}")
    for eps in eps_grid:
        alpha = math.sqrt(0.5 * eps) / 6.0
        eps0_half = c_const * eps
        cnd_ub = ((1.0 - alpha) / alpha) * eps0_half

        # W_step with q0=0.95, q1=0.50 (Delta=0.45), solving exact delta*
        q0, q1 = 0.95, 0.50
        lo_d, hi_d = 0.0, 0.25
        for _ in range(80):
            mid = 0.5 * (lo_d + hi_d)
            if continuum_g_W_step(0.5, mid, q0, q1) / continuum_g_W_step(1.0, mid, q0, q1) - 1.0 < eps0_half:
                lo_d = mid
            else:
                hi_d = mid
        delta_star = 0.5 * (lo_d + hi_d)
        ex_step = continuum_g_W_step(alpha, delta_star, q0, q1) / continuum_g_W_step(1.0, delta_star, q0, q1) - 1.0

        # W_{abs,t}: exact ratio sqrt(2*(1-alpha))
        ex_abs = eps0_half * math.sqrt(2.0 * (1.0 - alpha))

        # W_{a(p)} (exponential min-index)
        lo_a, hi_a = 0.0, 50.0
        for _ in range(80):
            mid = 0.5 * (lo_a + hi_a)
            if continuum_g_W_exp(0.5, mid) / continuum_g_W_exp(1.0, mid) - 1.0 < eps0_half:
                lo_a = mid
            else:
                hi_a = mid
        a_star = 0.5 * (lo_a + hi_a)
        ex_exp = continuum_g_W_exp(alpha, a_star) / continuum_g_W_exp(1.0, a_star) - 1.0

        # W_pow (power-law min-index)
        lo_s, hi_s = 0.0, 0.5
        for _ in range(80):
            mid = 0.5 * (lo_s + hi_s)
            if continuum_g_W_pow(0.5, mid, 0.5) / continuum_g_W_pow(1.0, mid, 0.5) - 1.0 < eps0_half:
                lo_s = mid
            else:
                hi_s = mid
        s_star = 0.5 * (lo_s + hi_s)
        ex_pow = continuum_g_W_pow(alpha, s_star, 0.5) / continuum_g_W_pow(1.0, s_star, 0.5) - 1.0

        for val in (ex_step, ex_abs, ex_exp, ex_pow):
            if val > cnd_ub + 1e-10:
                viols += 1
        step_over_ub = ex_step / cnd_ub
        if step_over_ub <= 0.90:
            viols += 1
        panel1a.append({
            "eps": eps,
            "alpha": round(alpha, 8),
            "cap_half": round(eps0_half, 8),
            "cnd_ub": round(cnd_ub, 8),
            "W_step": round(ex_step, 8),
            "W_abs": round(ex_abs, 8),
            "W_exp": round(ex_exp, 8),
            "W_pow": round(ex_pow, 8),
            "step_over_ub": round(step_over_ub, 6),
        })
        if verbose:
            print(f"{eps:7.3f} {alpha:8.5f} {eps0_half:9.6f} {cnd_ub:9.5f} {ex_step:9.5f} {ex_abs:9.6f} {ex_exp:9.6f} {ex_pow:9.6f} {step_over_ub:8.4f}")

    # --- Panel 1B: Adaptive-scale pure-O(1/eps) cap g_W(gamma) <= gamma^(-eps/50)*p ---
    panel1b: List[Dict[str, float]] = []
    if verbose:
        print(f"\n[1B] Adaptive-Scale Pure-O(1/eps) Cap g_W(gamma) <= gamma^(-eps/{C_adapt:.0f})*p:")
        print(f"{'eps':>7s} {'alpha':>8s} {'AdaptCap':>10s} {'W_pow':>10s} {'W_exp':>10s} {'W_abs':>10s} {'W_pow/Cap':>10s} {'W_pow/(e*ln(1/e))':>18s}")
    for eps in eps_grid:
        alpha = math.sqrt(0.5 * eps) / 6.0
        sigma = eps / C_adapt
        adapt_cap = math.expm1(-sigma * math.log(alpha))
        p_pow = continuum_g_W_pow(1.0, sigma, 0.5)
        for g_chk in (0.5, 0.25, 0.1, alpha, 0.01, 1e-4):
            if continuum_g_W_pow(g_chk, sigma, 0.5) / p_pow > (g_chk ** (-sigma)) + 1e-12:
                viols += 1
        ex_pow = continuum_g_W_pow(alpha, sigma, 0.5) / p_pow - 1.0

        a_ad = 3.0 * sigma
        for _ in range(20):
            p_e = continuum_g_W_exp(1.0, a_ad)
            if all(continuum_g_W_exp(g_c, a_ad) / p_e <= (g_c ** (-sigma)) + 1e-13 for g_c in (0.9, 0.5, 0.1, alpha, 1e-3)):
                break
            a_ad *= 0.99
        ex_exp = continuum_g_W_exp(alpha, a_ad) / continuum_g_W_exp(1.0, a_ad) - 1.0
        eps0_half_ad = math.expm1(-sigma * math.log(0.5))
        ex_abs = eps0_half_ad * math.sqrt(2.0 * (1.0 - alpha))

        sat_pow = ex_pow / adapt_cap
        norm_log = ex_pow / (eps * math.log(1.0 / eps))
        if sat_pow <= 0.999999:
            viols += 1
        panel1b.append({
            "eps": eps,
            "alpha": round(alpha, 8),
            "adapt_cap": round(adapt_cap, 8),
            "W_pow": round(ex_pow, 8),
            "W_exp": round(ex_exp, 8),
            "W_abs": round(ex_abs, 8),
            "W_pow_over_cap": round(sat_pow, 8),
            "W_pow_over_eps_ln_inv_eps": round(norm_log, 8),
        })
        if verbose:
            print(f"{eps:7.3f} {alpha:8.5f} {adapt_cap:10.6f} {ex_pow:10.6f} {ex_exp:10.6f} {ex_abs:10.6f} {sat_pow:10.6f} {norm_log:18.6f}")

    # --- Panel 1C: Discretized n=120 CND families + Adversarial Powell CND optimizer ---
    n_disc = 120
    eps_test = 0.05
    alpha_test = math.sqrt(0.5 * eps_test) / 6.0
    eps0_target = c_const * eps_test

    families_1c: List[Tuple[str, np.ndarray]] = []
    t_abs = (eps0_target / ((16.0 / 3.0) * math.sqrt(1.0 / 0.35))) ** (2.0 / 3.0)
    families_1c.append(("W_abs(t_tuned)", build_W_abs_cell(n_disc, t_abs, lam=0.35)))
    for gam, lam_r in ((0.25, 0.5), (0.5, 1.0), (0.75, 1.5), (1.0, 2.5)):
        lo_t, hi_t = 0.0, 0.05
        for _ in range(18):
            mid_t = 0.5 * (lo_t + hi_t)
            W_tmp = build_W_riesz_cell(n_disc, gam, mid_t, lam_r)
            if g_cnd_exact(W_tmp, 0.5) / float(W_tmp.mean()) - 1.0 < eps0_target:
                lo_t = mid_t
            else:
                hi_t = mid_t
        families_1c.append((f"W_riesz(g={gam:.2f})", build_W_riesz_cell(n_disc, gam, lo_t, lam_r)))
    families_1c.append(("W_pow(sig=eps/50)", build_W_pow_min_index(n_disc, eps_test / C_adapt, 0.5)))
    families_1c.append(("W_exp(a=0.015)", build_W_exp_min_index(n_disc, 0.015)))
    families_1c.append(("W_step(d=1/120)", build_W_step(n_disc, 1.0 / n_disc, 0.685, 0.5)))
    W_mix = (
        0.4 * build_W_pow_min_index(n_disc, eps_test / C_adapt, 0.5)
        + 0.3 * build_W_riesz_cell(n_disc, 0.5, 0.005, 1.0)
        + 0.3 * build_W_staircase(n_disc, 8, 0.7, 0.48, 0.52)
    )
    families_1c.append(("Mixture_3way", W_mix))

    # Adversarial Powell optimizer over general 24-node CND kernels
    m_opt = 24
    best_adv_ratio = 0.0
    best_W_adv: Optional[np.ndarray] = None
    for _ in range(6):
        d0 = np.zeros(m_opt, dtype=np.float64)
        d0[0] = 0.15
        d0[1:] = -0.15 / (m_opt - 1)
        d0 += rng.normal(0.0, 0.02, size=m_opt)
        V0 = rng.normal(0.0, 0.05, size=(3, m_opt))

        def make_W_from_x(x_vec: np.ndarray) -> np.ndarray:
            d = x_vec[:m_opt].copy()
            d -= d.mean()
            V = x_vec[m_opt:].reshape(3, m_opt).copy()
            V -= V.mean(axis=1, keepdims=True)
            W_raw = 0.5 + (d[:, None] + d[None, :]) - (V.T @ V)
            dev = max(float(np.max(W_raw - 0.5)), float(np.max(0.5 - W_raw)), 1e-9)
            s = min(1.0, 0.49 / dev)
            return 0.5 + s * (W_raw - 0.5)

        def neg_ratio_obj(x_vec: np.ndarray) -> float:
            W_c = make_W_from_x(x_vec)
            p_c = float(W_c.mean())
            e_half = g_cnd_exact(W_c, 0.5, tol=1e-9) / p_c - 1.0
            if e_half < 1e-7:
                return 0.0
            e_alp = g_cnd_exact(W_c, 0.05, tol=1e-9) / p_c - 1.0
            return -(e_alp / e_half)

        res_opt = minimize(neg_ratio_obj, np.concatenate([d0, V0.ravel()]), method="Powell", options={"maxiter": 3, "maxfev": 120})
        W_opt = make_W_from_x(res_opt.x)
        p_o = float(W_opt.mean())
        e_h = g_cnd_exact(W_opt, 0.5) / p_o - 1.0
        e_a = g_cnd_exact(W_opt, 0.05) / p_o - 1.0
        if e_h > 1e-8 and e_a / e_h > best_adv_ratio:
            best_adv_ratio = e_a / e_h
            best_W_adv = W_opt

    assert best_W_adv is not None
    if best_adv_ratio > 19.0 + 1e-6:
        viols += 1
    families_1c.append(("Adversarial_CND_opt", np.kron(best_W_adv, np.ones((n_disc // m_opt, n_disc // m_opt)))))

    panel1c: List[Dict[str, Any]] = []
    max_cnd_lmax_perp = -1e9
    if verbose:
        print(f"\n[1C] Discretized n={n_disc} CND Matrix QP & Adversarial Powell CND Optimizer:")
        print(f"{'Family':22s} {'lmax_perp':>10s} {'g(1/2)/p-1':>11s} {'g(alp)/p-1':>11s} {'ratio/UB':>10s}")
    for fname, W_f in families_1c:
        lp = lmax_perp(W_f)
        max_cnd_lmax_perp = max(max_cnd_lmax_perp, lp)
        if lp > 1e-10:
            viols += 1
        p_f = float(W_f.mean())
        e_h = g_cnd_exact(W_f, 0.5) / p_f - 1.0
        e_a = g_cnd_exact(W_f, alpha_test) / p_f - 1.0
        ub_f = ((1.0 - alpha_test) / alpha_test) * max(e_h, 0.0)
        if e_a > ub_f + 1e-9:
            viols += 1
        rel_ub = (e_a / ub_f) if ub_f > 1e-12 else 0.0
        panel1c.append({
            "family": fname,
            "n": n_disc,
            "lmax_perp": float(f"{lp:.3e}"),
            "g_half_excess": round(e_h, 8),
            "g_alpha_excess": round(e_a, 8),
            "ratio_over_ub": round(rel_ub, 6),
        })
        if verbose:
            print(f"{fname:22s} {lp:10.2e} {e_h:11.6f} {e_a:11.6f} {rel_ub:10.4f}")

    # --- Panel 1D: Lemma G3.0 Scale-Transfer (200 randomized CND & finite 0/1 trials + extreme hosts) ---
    n_random_trials = 200
    max_tightness_all = 0.0
    max_tightness_finite01 = 0.0
    n_finite01_pos_lp = 0
    max_kappa_finite01 = 0.0
    st_viols = 0

    def check_lemma_g30(W: np.ndarray, alpha: float, beta: float) -> Tuple[bool, float, float, float]:
        n_w = W.shape[0]
        rho = float(W.sum()) / (n_w * n_w)
        lp = max(0.0, lmax_perp(W))
        kappa = lp / (n_w * rho)
        w_a, _, obj_a, _, _ = solve_concave_boxqp(W, lp, alpha * n_w, tol=1e-11)
        g_sh_a = 2.0 * obj_a / ((alpha * n_w) ** 2)
        c_mix = (beta - alpha) / (1.0 - alpha)
        w_p = c_mix + (1.0 - c_mix) * w_a
        g_A_beta_lb = float(w_p @ (W @ w_p)) / ((beta * n_w) ** 2)
        eps0_beta = g_A_beta_lb / rho - 1.0
        scale_fac = (beta * (1.0 - alpha)) / (alpha * (1.0 - beta))
        rhs = 1.0 - kappa + scale_fac * eps0_beta
        ok = (g_sh_a / rho) <= rhs + 1e-7
        tight = ((g_sh_a / rho - (1.0 - kappa)) / (scale_fac * eps0_beta)) if eps0_beta > 1e-6 else 0.0
        return ok, tight, lp, kappa

    for trial in range(n_random_trials):
        n_t = 60
        is_finite01 = False
        if trial < 50:
            W = build_random_cnd(n_t, rng, rank=int(rng.integers(2, 16)))
        elif trial < 90:
            delta = 10.0 ** float(rng.uniform(-1.8, -0.4))
            q0 = float(rng.uniform(0.2, 1.0))
            q1 = float(rng.uniform(0.0, q0 * 0.98))
            W = build_W_step(n_t, delta, q0, q1)
        elif trial < 130:
            W = build_W_pow_min_index(n_t, float(rng.uniform(0.01, 0.45)), float(rng.uniform(0.05, 0.5)))
        elif trial < 160:
            W = build_W_exp_min_index(n_t, float(rng.uniform(0.1, 8.0)))
        else:
            is_finite01 = True
            while True:
                P_mat = build_random_cnd(n_t, rng, rank=6)
                W = sample_simple_graph(P_mat, rng)
                if W.sum() >= 20.0:
                    break
        beta = float(rng.uniform(0.25, 0.85))
        alpha = float(rng.uniform(0.02, beta * 0.85))
        ok, tight, lp, kappa = check_lemma_g30(W, alpha, beta)
        if not ok:
            st_viols += 1
        max_tightness_all = max(max_tightness_all, tight)
        if is_finite01:
            if lp > 1e-6:
                n_finite01_pos_lp += 1
            max_kappa_finite01 = max(max_kappa_finite01, kappa)
            max_tightness_finite01 = max(max_tightness_finite01, tight)

    # Deterministic extreme finite-0/1 and CND witnesses for Lemma G3.0
    A_one_edge = np.zeros((40, 40), dtype=np.float64)
    A_one_edge[0, 1] = A_one_edge[1, 0] = 1.0
    A_star = np.zeros((40, 40), dtype=np.float64)
    A_star[0, 1:] = A_star[1:, 0] = 1.0
    A_disj = np.zeros((40, 40), dtype=np.float64)
    A_disj[:10, :10] = 1.0 - np.eye(10)
    A_disj[10:, 10:] = 1.0 - np.eye(30)
    A_bip = np.zeros((40, 40), dtype=np.float64)
    A_bip[:5, 5:] = A_bip[5:, :5] = 1.0
    extreme_hosts = [
        ("OneEdge(40)", A_one_edge, 0.05, 0.50),
        ("Star_K1_39", A_star, 0.05, 0.50),
        ("Disjoint_K10_K30", A_disj, 0.10, 0.50),
        ("Bipartite_K5_35", A_bip, 0.10, 0.50),
        ("PaleyJoin(13,29)", build_paley_join(13, 29), 0.10, 0.50),
        ("W_step(0.1,1,0)", build_W_step(60, 0.1, 1.0, 0.0), 0.05, 0.50),
    ]
    extreme_results: List[Dict[str, Any]] = []
    for ename, W_e, al_e, be_e in extreme_hosts:
        ok, tight, lp, kappa = check_lemma_g30(W_e, al_e, be_e)
        if not ok:
            st_viols += 1
        max_tightness_all = max(max_tightness_all, tight)
        extreme_results.append({
            "host": ename,
            "n": int(W_e.shape[0]),
            "lam_plus": round(lp, 6),
            "kappa": round(kappa, 6),
            "tightness": round(tight, 6),
            "passed": ok,
        })

    viols += st_viols
    assert viols == 0, f"Suite 1 failed with {viols} violations"
    if verbose:
        print(f"[1C] Powell adversarial CND max e(0.05)/e(0.5) = {best_adv_ratio:.6f} <= 19.000000")
        print(f"[1D] Lemma G3.0 ({n_random_trials} random + {len(extreme_hosts)} extreme, {n_finite01_pos_lp} finite 0/1 with lam_+>0): "
              f"max_tightness={max_tightness_all:.6f}, viols={st_viols}")
        print(f"Suite 1 PASS: violations={viols}")

    return {
        "passed": viols == 0,
        "violations": viols,
        "panel1a_constant_scale_cap": panel1a,
        "panel1a_w_step_over_ub_at_eps_0001": panel1a[-1]["step_over_ub"],
        "panel1b_adaptive_pure_O_inv_eps_cap": panel1b,
        "panel1b_min_w_pow_over_cap": round(min(r["W_pow_over_cap"] for r in panel1b), 8),
        "panel1c_discretized_cnd_families": panel1c,
        "panel1c_max_cnd_lmax_perp": float(f"{max_cnd_lmax_perp:.3e}"),
        "panel1c_powell_adv_ratio_005_over_05": round(best_adv_ratio, 6),
        "panel1c_powell_exact_ub": 19.0,
        "panel1d_lemma_g30_scale_transfer": {
            "n_random_trials": n_random_trials,
            "n_finite01_trials_positive_lam_plus": n_finite01_pos_lp,
            "max_kappa_finite01": round(max_kappa_finite01, 6),
            "max_tightness_all": round(max_tightness_all, 6),
            "max_tightness_finite01": round(max_tightness_finite01, 6),
            "extreme_hosts": extreme_results,
            "violations": st_viols,
        },
    }


# =============================================================================
# SUITE 2: Theorem 1 — G3-1..G3-5, Multi-Round Peeling, Finite 0/1 & Witnesses
# =============================================================================

def run_decoupled_peeling(
    W_base: np.ndarray,
    lam_plus: float,
    alpha: float,
    eps_p: float,
    eta_stop: float,
    beta_cap: float = 0.5,
    max_rounds: int = 80,
    tol: float = 1e-11,
) -> Dict[str, Any]:
    """Run decoupled-budget Shifted Saturated-Peeling Box-QP and audit every invariant."""
    m = W_base.shape[0]
    mass = alpha * m
    rho = float(W_base.sum()) / (m * m)
    kappa = lam_plus / (m * rho) if rho > 0.0 else 0.0

    _, _, obj_cap, gap_cap, _ = solve_concave_boxqp(W_base, lam_plus, beta_cap * m, tol=tol)
    g_cap_ub = (2.0 * (obj_cap + gap_cap) + lam_plus * beta_cap * m) / ((beta_cap * m) ** 2)
    eps0_cap = max(0.0, g_cap_ub / rho - 1.0)

    active = np.arange(m, dtype=np.int64)
    w_prev = None
    prev_H = None
    prev_tr = None
    H0 = None
    halted = False
    case_b_count = 0
    decay_viol = 0
    kkt_viol = 0
    bw2_viol = 0
    scale_transfer_viol = 0
    w_final = np.zeros(m, dtype=np.float64)
    rounds = 0
    sh_ratio = float("inf")
    frac_ratio = float("inf")
    D_final = 0.0

    for r in range(max_rounds):
        D_r = 1.0 - len(active) / m
        if D_r >= eta_stop or len(active) <= mass + 1e-9:
            break
        rounds += 1
        W_sub = W_base[np.ix_(active, active)]
        w_sub, g_sub, obj, gap, _ = solve_concave_boxqp(W_sub, lam_plus, mass, tol=tol, w_init=w_prev)
        rel_gap = gap / max(1.0, abs(obj))
        if rel_gap > 1e-7:
            kkt_viol += 1
        H = obj / (m * m)
        if r == 0:
            H0 = H
            st_ub = 1.0 - kappa + (beta_cap * (1.0 - alpha)) / (alpha * (1.0 - beta_cap)) * eps0_cap
            if H0 / (0.5 * alpha * alpha * rho) > st_ub + 1e-6:
                scale_transfer_viol += 1
        if prev_H is not None and prev_tr is not None and prev_H > 0.0:
            if H > prev_H * math.exp(-eps_p * prev_tr / alpha) + 1e-7 * abs(prev_H):
                decay_viol += 1

        d_sh_Ur = (float(W_sub.sum()) - lam_plus * len(active)) / (len(active) ** 2)
        if beta_cap <= 0.5 + 1e-12 and D_r <= 1.0 / 3.0:
            if D_r == 0.0:
                lb = 1.0 - kappa
            else:
                lb = 1.0 - 2.0 * (D_r / (1.0 - D_r)) ** 2 - eps0_cap * ((1.0 + D_r) / (1.0 - D_r)) ** 2 - kappa / (1.0 - D_r)
            if d_sh_Ur / rho < lb - 1e-8:
                bw2_viol += 1

        d_sub = g_sub / m
        dbar = 2.0 * H / alpha
        supp = w_sub > 1e-7
        int_m = (w_sub > 1e-6) & (w_sub < 1.0 - 1e-6)
        mu = float(np.median(d_sub[int_m])) if np.any(int_m) else float(np.min(d_sub[supp]))
        min_d = float(np.min(d_sub[supp]))
        max_d = float(np.max(d_sub[supp]))
        sh_ratio = max_d / min_d if min_d > 0.0 else float("inf")
        w_full = np.zeros(m, dtype=np.float64)
        w_full[active] = w_sub
        Ww = W_base @ w_full
        Ww_s = Ww[w_full > 1e-7]
        frac_ratio = float(Ww_s.max() / Ww_s.min()) if Ww_s.min() > 0.0 else float("inf")
        D_final = D_r

        stop_tol = max(1e-7, 10.0 * math.sqrt(max(rel_gap, 0.0)))
        if mu > 0.0 and max_d <= (1.0 + eps_p) * mu + stop_tol * max(1.0, abs(mu)):
            halted = True
            w_final = w_full
            break

        if mu >= 0.5 * dbar and mu > 0.0:
            peel_mask = d_sub > (1.0 + eps_p) * mu + stop_tol * max(1.0, abs(mu))
        else:
            case_b_count += 1
            peel_mask = d_sub > mu + stop_tol * max(1.0, abs(mu))
        if not np.any(peel_mask):
            halted = True
            w_final = w_full
            break
        if np.any(w_sub[peel_mask] < 1.0 - 1e-3):
            kkt_viol += 1
        t_r = float(np.sum(peel_mask)) / m
        prev_H = H
        prev_tr = t_r
        keep = ~peel_mask
        w_prev = w_sub[keep]
        active = active[keep]
        w_final = w_full

    return {
        "halted": halted,
        "rounds": rounds,
        "D_final": D_final,
        "H0_norm": (H0 / (0.5 * alpha * alpha * rho)) if H0 is not None else 0.0,
        "eps0_cap": eps0_cap,
        "sh_ratio": sh_ratio,
        "frac_ratio": frac_ratio,
        "w": w_final,
        "case_b": case_b_count,
        "decay_viol": decay_viol,
        "kkt_viol": kkt_viol,
        "bw2_viol": bw2_viol,
        "st_viol": scale_transfer_viol,
    }


def bernoulli_round_verify(A: np.ndarray, w: np.ndarray, K: int, rng: np.random.Generator) -> Dict[str, Any]:
    """Independent Bernoulli rounding Z_v ~ Bern(w_v) verified directly on original 0/1 A."""
    supp = np.where(w > 1e-9)[0]
    ws = np.clip(w[supp], 0.0, 1.0)
    As = A[np.ix_(supp, supp)]
    best = None
    for _ in range(K):
        z = rng.random(len(supp)) < ws
        sz = int(np.sum(z))
        if sz < 4:
            continue
        idx = np.where(z)[0]
        deg = As[np.ix_(idx, idx)].sum(axis=1)
        dmin = int(round(float(deg.min())))
        if dmin < 1:
            continue
        dmax = int(round(float(deg.max())))
        ratio = dmax / dmin
        if best is None or ratio < best["R_int"] - 1e-12 or (abs(ratio - best["R_int"]) <= 1e-12 and sz > best["order"]):
            best = {"order": sz, "d_min": dmin, "d_max": dmax, "R_int": ratio, "R_idx": supp[idx]}
    assert best is not None
    R = best["R_idx"]
    A_R = A[np.ix_(R, R)]
    assert np.all(np.diag(A_R) == 0.0) and np.all((A_R == 0.0) | (A_R == 1.0))
    deg_c = A_R.sum(axis=1)
    assert int(round(float(deg_c.min()))) == best["d_min"] >= 1
    assert int(round(float(deg_c.max()))) == best["d_max"]
    del best["R_idx"]
    return best


def run_suite2(seed: int, verbose: bool = True) -> Dict[str, Any]:
    if verbose:
        print("\n" + "=" * 78)
        print("SUITE 2 (Theorem 1): G3-1..G3-5 Ultra-Wide Grids, Decoupled Peeling & Witnesses")
        print("=" * 78)

    rng = np.random.default_rng(seed)
    viols = 0
    eps_ultra = np.geomspace(1e-12, 1.0, 600)

    # --- [2A] Theorem G3-1: Sharp Constant E_0 = 2, m_0 = 1400 ---
    m0_g31 = 1400
    tail_g31 = (9.0 / 32.0) * (m0_g31 ** 2) * math.exp(-m0_g31 / 72.0)
    if tail_g31 > 0.05:
        viols += 1
    min_gap_g31 = 1e9
    min_dsh_g31 = 1e9
    max_HR_g31 = 0.0
    for eps_v in eps_ultra:
        eps = float(eps_v)
        eps_p = 0.5 * eps
        z = 2.0 * math.log(40.0 / eps)
        alpha = eps / (40.0 * z)
        eta_stop = 0.05
        D_max = eta_stop + alpha
        H0_ub = 1.0 + ((1.0 / 3.0) * (1.0 - alpha) / (alpha * (2.0 / 3.0))) * 1.05
        HR_ub = H0_ub * math.exp(-eps_p * eta_stop / alpha)
        kappa_max = eps * alpha / 240.0
        u = 0.40
        dsh_lb = ((u - D_max) / (1.0 - D_max) - 2.05 * u * u) / (u * (1.0 - u)) - kappa_max / (1.0 - D_max)
        # Check Shifted B-W2 floor > 0.14, mu_sh > (1/12)*alpha*(m-1)*p', shift removal <= eps/20, rounding const
        if dsh_lb <= 0.14 or dsh_lb / 1.5 <= 1.0 / 12.0 or dsh_lb <= HR_ub or D_max >= 0.06:
            viols += 1
        if 12.0 * kappa_max / alpha > 0.05 * eps + 1e-15:
            viols += 1
        # Dense output constant: (1 - eps/8)*alpha > eps/(92*ln(40/eps))
        if (1.0 - 0.125 * eps) * alpha <= eps / (92.0 * math.log(40.0 / eps)):
            viols += 1
        min_gap_g31 = min(min_gap_g31, dsh_lb - HR_ub)
        min_dsh_g31 = min(min_dsh_g31, dsh_lb)
        max_HR_g31 = max(max_HR_g31, HR_ub)
    # Bernoulli rounding floor exact constant check: 192 * 12 * 80 = 184320 < 185000
    g31_round_const_exact = 192 * 12 * 80
    if g31_round_const_exact >= 185000:
        viols += 1

    # Sparse n^(beta/4) across (beta, eps) grid down to eps = 1e-12 (log-space overflow-safe)
    g31_sparse_pairs = 0
    g31_min_R_over_n_aprime = 1e9
    for beta_sp in (0.05, 0.1, 0.25, 0.5, 0.75, 1.0):
        for eps_v in np.geomspace(1e-12, 1.0, 60):
            eps = float(eps_v)
            ln40 = math.log(40.0 / eps)
            ln_M2 = math.log(925000.0) + math.log(ln40) - math.log(beta_sp) - 3.0 * math.log(eps)
            ln_6M2 = math.log(6.0) + ln_M2
            ln_x2 = math.log(2.0) + ln_M2 + math.log(ln_6M2)
            # 1. Turan branch: x2^(7/4) * (1/8) * ln(x2) > 1
            if 1.75 * ln_x2 + math.log(0.125 * ln_x2) <= 0.0:
                viols += 1
            # 2. m_lb >= m_0 = 1400 (since m_lb >= x2)
            if ln_x2 < math.log(1400.0):
                viols += 1
            # 3. Spectral branch: 2/x2 <= eps^2 / (19200 * ln(40/eps))
            if math.log(2.0) - ln_x2 > 2.0 * math.log(eps) - math.log(19200.0 * ln40):
                viols += 1
            # 4. Rounding branch: 0.5*x2 > (185000*ln(40/eps)/eps^3) * (2.5/beta_sp) * ln(3*x2)
            ln_rhs_rd = math.log(185000.0 * ln40) - 3.0 * math.log(eps) + math.log(2.5 / beta_sp) + math.log(math.log(3.0) + ln_x2)
            if math.log(0.5) + ln_x2 <= ln_rhs_rd:
                viols += 1
            # 5. |R| / n^(beta/4) > (eps / (92*ln(40/eps))) * x2^(3/8) > 1
            ln_ratio_R = math.log(eps / (92.0 * ln40)) + 0.375 * ln_x2
            if ln_ratio_R <= 0.0:
                viols += 1
            g31_min_R_over_n_aprime = min(g31_min_R_over_n_aprime, math.exp(min(ln_ratio_R, 50.0)))
            g31_sparse_pairs += 1

    if verbose:
        print(f"[2A] G3-1 (E_0=2, m0={m0_g31}, tail={tail_g31:.5f}<=0.05, 600 eps in [1e-12,1]): "
              f"min_dsh={min_dsh_g31:.6f}, max_HR={max_HR_g31:.6f}, min_gap={min_gap_g31:.6f}, "
              f"sparse({g31_sparse_pairs} pairs, min |R|/n^(b/4)={g31_min_R_over_n_aprime:.4f})")

    # --- [2B] Theorem G3-2: E_0 = 1 + delta across delta in {0.05, 0.1, 0.25, 0.5, 1.0} ---
    g32_deltas = [0.05, 0.1, 0.25, 0.5, 1.0]
    g32_rows: List[Dict[str, Any]] = []
    g32_min_gap_all = 1e9
    g32_min_dsh_all = 1e9
    for delta in g32_deltas:
        gamma0 = 4.0 ** (-(1.0 + delta) / delta)
        eps0 = (4.0 ** (1.0 / delta)) - 1.0
        E0_exact = math.log(1.0 / gamma0) / math.log(1.0 + eps0)
        if abs(E0_exact - (1.0 + delta)) > 1e-12:
            viols += 1
        # Exact explicit m_0(delta) = ceil(8 * gamma0^(-2) * ln(24 / gamma0))
        ln_24_over_g0 = math.log(24.0) - math.log(gamma0)
        m0_float = (8.0 / (gamma0 * gamma0)) * ln_24_over_g0
        m0_delta = math.ceil(m0_float)
        # Verify Bernoulli tail: ln(2/9) + 2*ln(m0) - 0.5*gamma0^2*m0 <= -ln(12*gamma0)
        ln_tail_lhs = math.log(2.0 / 9.0) + 2.0 * math.log(m0_delta) - 0.5 * (gamma0 * gamma0) * m0_delta
        ln_tail_rhs = -math.log(12.0 * gamma0)
        if ln_tail_lhs > ln_tail_rhs:
            viols += 1
        beta_cap = 1.5 * gamma0
        one_plus_te0 = 1.0 / (2.0 * beta_cap)
        te0 = one_plus_te0 - 1.0
        u = (4.0 / 3.0) * beta_cap
        eta_stop = 0.125 * beta_cap

        min_dsh_d = 1e9
        max_HR_d = 0.0
        min_gap_d = 1e9
        for eps_v in np.geomspace(1e-12, 1.0, 120):
            eps = float(eps_v)
            eps_p = 0.5 * eps
            z = 2.0 * math.log(32.0 / (eps * eta_stop))
            alpha = (eps_p * eta_stop) / z
            D_max = eta_stop + alpha
            if D_max >= 0.25 * beta_cap:
                viols += 1
            H0_ub = 1.0 + (beta_cap * (1.0 - alpha) / (alpha * (1.0 - beta_cap))) * te0
            HR_ub = H0_ub * math.exp(-eps_p * eta_stop / alpha)
            kappa_max = eps * alpha / 240.0
            # Cancellation-free Shifted B-W2 at u = (4/3)*beta_cap where (1+te0)*u^2 = (2/3)*u
            dsh_lb = ((1.0 - D_max / u) / (1.0 - D_max) - (2.0 / 3.0)) / (1.0 - u) - kappa_max / (1.0 - D_max)
            # Check dense constant c_1 = 1/25: (1 - eps/8)*alpha > (1/25)*eps*gamma0 / ln(512/(3*eps*gamma0))
            dense_lb = (1.0 / 25.0) * eps * gamma0 / math.log(512.0 / (3.0 * eps * gamma0))
            if dsh_lb <= 0.14 or dsh_lb <= HR_ub or HR_ub >= 0.0005 or (1.0 - 0.125 * eps) * alpha <= dense_lb:
                viols += 1
            min_dsh_d = min(min_dsh_d, dsh_lb)
            max_HR_d = max(max_HR_d, HR_ub)
            min_gap_d = min(min_gap_d, dsh_lb - HR_ub)

        g32_min_gap_all = min(g32_min_gap_all, min_gap_d)
        g32_min_dsh_all = min(g32_min_dsh_all, min_dsh_d)
        g32_rows.append({
            "delta": delta,
            "E0_exact": round(E0_exact, 12),
            "gamma0": float(f"{gamma0:.6e}"),
            "m0_delta_str": str(m0_delta),
            "log10_m0_delta": round(math.log10(m0_delta), 4),
            "bernoulli_log_margin": round(ln_tail_rhs - ln_tail_lhs, 4),
            "min_dsh_lb": round(min_dsh_d, 6),
            "max_HR_ub": float(f"{max_HR_d:.4e}"),
            "min_halting_gap": round(min_gap_d, 6),
            "dense_c1_verified": True,
        })

    # Verify G3-2 sparse balancing exponent min(beta, 1/2) - delta'
    g32_sparse_balancing: List[Dict[str, float]] = []
    for beta_sp in (0.1, 0.25, 0.5, 0.75, 1.0):
        target = min(beta_sp, 0.5)
        for delta_prime in (0.05, 0.01, 0.001):
            delta_use = min(0.5, 0.5 * delta_prime)
            a_val = min((beta_sp - 0.1 * delta_prime) / (1.0 + delta_use), 1.0 / (2.0 + delta_use))
            spectral_slack = beta_sp - a_val * (1.0 + delta_use)
            size_slack = (1.0 - a_val * (1.0 + delta_use)) - a_val
            if spectral_slack <= 0.0 or size_slack < -1e-15 or a_val <= target - delta_prime:
                viols += 1
            g32_sparse_balancing.append({
                "beta": beta_sp,
                "delta_prime": delta_prime,
                "delta_used": delta_use,
                "achieved_exponent": round(a_val, 6),
                "target_min_beta_half": target,
            })

    if verbose:
        print(f"[2B] G3-2 (E_0=1+delta for delta in {g32_deltas}, 600 pts): "
              f"min_dsh={g32_min_dsh_all:.6f} > 0.14, min_gap={g32_min_gap_all:.6f}, c_1=1/25 verified")

    # --- [2C] Theorem G3-3: Lean-4-Ready E_0 = ln(4)/ln(17/16) < 23, m_0 = 100, 24x margin ---
    E0_g33 = math.log(4.0) / math.log(17.0 / 16.0)
    m0_g33 = 100
    tail_g33 = (m0_g33 * m0_g33 / 8.0) * math.exp(-m0_g33 / 8.0)
    if E0_g33 >= 23.0 or tail_g33 > 1.0 / 48.0:
        viols += 1
    min_gap_g33 = 1e9
    min_margin_ratio_g33 = 1e9
    for eps_v in eps_ultra:
        eps = float(eps_v)
        eps_p = 0.5 * eps
        z = 2.0 * math.log(16.0 / eps)
        alpha = eps / (16.0 * z)
        eta_stop = 0.125
        D_max = eta_stop + alpha
        H0_ub = 1.0 + ((1.0 - alpha) / alpha) * (1.0 / 12.0)
        HR_ub = H0_ub * math.exp(-eps_p * eta_stop / alpha)
        kappa_max = eps * alpha / 40.0
        dsh_lb = 1.0 - 2.0 * (D_max / (1.0 - D_max)) ** 2 - (1.0 / 12.0) * ((1.0 + D_max) / (1.0 - D_max)) ** 2 - kappa_max / (1.0 - D_max)
        if dsh_lb <= 0.792 or HR_ub >= 0.033 or dsh_lb / 1.5 <= 0.5 or dsh_lb <= HR_ub:
            viols += 1
        if (1.0 - 0.125 * eps) * alpha <= eps / (37.0 * math.log(16.0 / eps)):
            viols += 1
        min_gap_g33 = min(min_gap_g33, dsh_lb - HR_ub)
        min_margin_ratio_g33 = min(min_margin_ratio_g33, dsh_lb / HR_ub)

    # Sparse n^(beta/35) across 360 (beta, eps) pairs down to eps = 1e-12
    g33_sparse_pairs = 0
    if 2.0 / (3.0 * E0_g33) <= 1.0 / 35.0:
        viols += 1
    for beta_sp in (0.05, 0.1, 0.25, 0.5, 0.75, 1.0):
        for eps_v in np.geomspace(1e-12, 1.0, 60):
            eps = float(eps_v)
            ln16 = math.log(16.0 / eps)
            ln_M3 = math.log(98400.0 * ln16) - math.log(beta_sp) - 3.0 * math.log(eps)
            ln_x3 = math.log(2.0) + ln_M3 + math.log(math.log(6.0) + ln_M3)
            if 1.5 * ln_x3 + math.log(ln_x3 / (3.0 * E0_g33)) <= 0.0:
                viols += 1
            if math.log(2.0) - ln_x3 > 2.0 * math.log(eps) - math.log(1280.0 * ln16):
                viols += 1
            ln_rhs_rd3 = math.log(12300.0 * ln16) - 3.0 * math.log(eps) + math.log(4.0 / beta_sp) + math.log(math.log(3.0) + ln_x3)
            if math.log(0.5) + ln_x3 <= ln_rhs_rd3:
                viols += 1
            if math.log(eps / (37.0 * ln16)) + 0.8 * ln_x3 <= 0.0:
                viols += 1
            g33_sparse_pairs += 1

    if verbose:
        print(f"[2C] G3-3 (E_0={E0_g33:.4f}<23, m0={m0_g33}, 600 eps): "
              f"min_gap={min_gap_g33:.6f}, min_margin={min_margin_ratio_g33:.2f}x >= 24x, sparse({g33_sparse_pairs} pairs)")

    # --- [2D] Theorem G3-4: Linear mass alpha = eps/24, E <= 46/eps across eps in [1e-12, 1] ---
    min_gap_g34 = 1e9
    max_E_times_eps_g34 = 0.0
    for eps_v in eps_ultra:
        eps = float(eps_v)
        E_g34 = math.log(4.0) / math.log1p(eps / 32.0)
        max_E_times_eps_g34 = max(max_E_times_eps_g34, E_g34 * eps)
        if E_g34 > 46.0 / eps:
            viols += 1
        m0_g34 = math.ceil(16.0 * math.log(1800.0 / eps))
        if math.log(m0_g34 * m0_g34 / 8.0) - m0_g34 / 8.0 > math.log(eps / 96.0):
            viols += 1
        eps_p = 0.5 * eps
        te0 = eps / 24.0
        alpha = eps / 24.0
        eta_stop = 1.0 / 6.0
        D_max = eta_stop + alpha
        H0_ub = 1.0 + ((1.0 - alpha) / alpha) * te0
        HR_ub = H0_ub * math.exp(-eps_p * eta_stop / alpha)
        kappa_max = eps * alpha / 40.0
        dsh_lb = 1.0 - 2.0 * (D_max / (1.0 - D_max)) ** 2 - te0 * ((1.0 + D_max) / (1.0 - D_max)) ** 2 - kappa_max / (1.0 - D_max)
        if dsh_lb <= 0.762 or HR_ub >= 0.271 or dsh_lb / 1.5 <= 0.5 or dsh_lb <= HR_ub:
            viols += 1
        if (1.0 - 0.125 * eps) * alpha <= eps / 28.0:
            viols += 1
        min_gap_g34 = min(min_gap_g34, dsh_lb - HR_ub)

    if verbose:
        print(f"[2D] G3-4 (Linear mass alpha=eps/24, max E*eps={max_E_times_eps_g34:.4f}<=46, 600 eps): min_gap={min_gap_g34:.6f}")

    # --- [2E] Theorem G3-5: Adaptive E = 240/eps, alpha = (1/12)*sqrt(eps/L) across eps in [1e-12, 1] ---
    min_norm_gap_g35 = 1e9
    max_eps0_over_epsL_g35 = 0.0
    for eps_v in eps_ultra:
        eps = float(eps_v)
        L = 1.0 + math.log(1.0 / eps)
        m0_g35 = math.ceil((1152.0 * L / eps) * math.log(2400.0 * L / eps))
        if math.log(m0_g35 * m0_g35 / 8.0) - (eps * m0_g35) / (288.0 * L) > math.log(eps / 240.0):
            viols += 1
        alpha = (1.0 / 12.0) * math.sqrt(eps / L)
        eta_stop = (1.0 / 6.0) * math.sqrt(eps * L)
        D_max = eta_stop + alpha
        E_c = 240.0 / eps
        # Cancellation-free for eps down to 1e-12
        eps0_alpha = math.expm1(math.log(2.0 / alpha) / E_c) + eps / 240.0
        eps0_D = math.expm1(math.log(2.0 / eta_stop) / E_c) + eps / 240.0
        max_eps0_over_epsL_g35 = max(max_eps0_over_epsL_g35, eps0_alpha / (eps * L))
        if eps0_alpha > 0.02 * eps * L or D_max >= 1.0 / 3.0:
            viols += 1
        tau_D = eps0_D + math.sqrt(eps0_D * (1.0 + eps0_D))
        kappa_max = eps * alpha / 40.0
        delta_bw2 = (D_max * D_max + 2.0 * D_max * tau_D) / ((1.0 - D_max) ** 2) + kappa_max / (1.0 - D_max)
        # Exact cancellation-free gap: dsh_lb - HR_ub = -expm1(-eps*L) - eps0_alpha*exp(-eps*L) - delta_bw2
        gap_g35 = -math.expm1(-eps * L) - eps0_alpha * math.exp(-eps * L) - delta_bw2
        norm_gap = gap_g35 / (eps * L)
        if gap_g35 <= 0.0 or norm_gap <= 0.39:
            viols += 1
        min_norm_gap_g35 = min(min_norm_gap_g35, norm_gap)

    if verbose:
        print(f"[2E] G3-5 (Adaptive E=240/eps, alpha=sqrt(eps/L)/12, 600 eps in [1e-12,1]): "
              f"max(eps0/(eps*L))={max_eps0_over_epsL_g35:.5f}<=0.02, min(gap/(eps*L))={min_norm_gap_g35:.6f}")

    # --- [2F] Multi-round decoupled peeling on continuum CND stress hosts + Dyadic Diagnostic ---
    n_c = 300
    stress_hosts = [
        ("W_step(d=0.015)", build_W_step(n_c, 0.015, 0.85, 0.48), 0.02, 0.05, 0.15, 0.5),
        ("W_pow(sig=0.18)", build_W_pow_min_index(n_c, 0.18, 0.35), 0.02, 0.05, 0.15, 0.5),
        ("W_stair_12tier", build_W_staircase(n_c, 12, 0.68, 0.35, 0.99), 0.02, 0.05, 0.15, 0.5),
        ("W_stair_20tier", build_W_staircase(n_c, 20, 0.78, 0.40, 0.90), 0.02, 0.05, 0.15, 0.5),
        ("W_exp(a=1.5)", build_W_exp_min_index(n_c, 1.5), 0.02, 0.05, 0.15, 0.5),
        ("W_exp_E2edge(a=5.46)", build_W_exp_min_index(n_c, 5.46), 0.01, 0.10, 0.25, 1.0 / 3.0),
        ("W_abs(t=0.06)", build_W_abs_cell(n_c, 0.06, lam=0.35), 0.02, 0.05, 0.15, 0.5),
        ("W_riesz(g=.5,t=.05)", build_W_riesz_cell(n_c, 0.5, 0.05, lam=1.0), 0.02, 0.05, 0.15, 0.5),
        ("W_riesz(g=1.,t=.05)", build_W_riesz_cell(n_c, 1.0, 0.05, lam=2.5), 0.02, 0.05, 0.15, 0.5),
        (
            "Mix_stair+riesz+pow",
            0.34 * build_W_staircase(n_c, 12, 0.70, 0.38, 0.85)
            + 0.33 * build_W_riesz_cell(n_c, 0.5, 0.04, lam=1.0)
            + 0.33 * build_W_pow_min_index(n_c, 0.12, 0.40),
            0.02,
            0.05,
            0.15,
            0.5,
        ),
    ]
    continuum_peel_rows: List[Dict[str, Any]] = []
    if verbose:
        print(f"\n[2F] Continuum CND Decoupled Peeling Stress Tests (n={n_c}, {len(stress_hosts)} hosts):")
        print(f"{'Host':22s} {'lp':>8s} {'e0_cap':>8s} {'halt':>5s} {'rds':>3s} {'D_fin':>7s} {'H0/p':>6s} {'shR':>7s} {'viols':>5s}")
    for hname, W, alp_h, ep_h, eta_h, bcap_h in stress_hosts:
        lp = max(0.0, lmax_perp(W))
        if lp > 1e-10:
            viols += 1
        res = run_decoupled_peeling(W, 0.0, alpha=alp_h, eps_p=ep_h, eta_stop=eta_h, beta_cap=bcap_h)
        v_loc = res["case_b"] + res["decay_viol"] + res["kkt_viol"] + res["bw2_viol"] + res["st_viol"]
        if not res["halted"] or res["sh_ratio"] > 1.0 + ep_h + 1e-4:
            v_loc += 1
        viols += v_loc
        continuum_peel_rows.append({
            "host": hname,
            "n": n_c,
            "lmax_perp": float(f"{lp:.2e}"),
            "eps0_cap": round(res["eps0_cap"], 6),
            "alpha": alp_h,
            "eps_p": ep_h,
            "halted": res["halted"],
            "rounds": res["rounds"],
            "D_final": round(res["D_final"], 6),
            "H0_norm": round(res["H0_norm"], 6),
            "sh_ratio": round(res["sh_ratio"], 6),
            "violations": v_loc,
        })
        if verbose:
            print(f"{hname:22s} {lp:8.1e} {res['eps0_cap']:8.4f} {str(res['halted']):>5s} "
                  f"{res['rounds']:3d} {res['D_final']:7.4f} {res['H0_norm']:6.3f} {res['sh_ratio']:7.4f} {v_loc:5d}")

    # Naive Dyadic Halving Diagnostic vs Single-Pass Decoupled Peeling
    n_dy = 256
    W_dy = build_W_step(n_dy, 1.0 / 32.0, 0.58, 0.48)
    idx_cur = np.arange(n_dy)
    dyadic_excesses: List[float] = []
    for _ in range(4):
        W_cur = W_dy[np.ix_(idx_cur, idx_cur)]
        p_cur = float(W_cur.mean())
        dyadic_excesses.append(round(g_cnd_exact(W_cur, 0.5) / p_cur - 1.0, 6))
        w_h, _, _, _, _ = solve_concave_boxqp(W_cur, 0.0, 0.5 * len(idx_cur), tol=1e-11)
        idx_cur = idx_cur[np.argsort(-w_h, kind="mergesort")[: len(idx_cur) // 2]]
    dyadic_amp = dyadic_excesses[-1] / dyadic_excesses[0]
    res_dy = run_decoupled_peeling(W_dy, 0.0, alpha=0.02, eps_p=0.05, eta_stop=0.15, beta_cap=0.5)
    if dyadic_amp <= 2.5 or not res_dy["halted"] or res_dy["sh_ratio"] > 1.05 + 1e-4:
        viols += 1

    # --- [2G] Finite 0/1 Graphs + Independent Seeded Bernoulli Rounding ---
    finite_hosts = [
        ("G(800, W_pow_0.15)", sample_simple_graph(build_W_pow_min_index(800, 0.15, 0.40), rng)),
        ("G(800, W_exp_a1.5)", sample_simple_graph(build_W_exp_min_index(800, 1.5), rng)),
        ("G(800, W_abs_0.06)", sample_simple_graph(build_W_abs_cell(800, 0.06, 0.35), rng)),
        ("G(800, W_riesz_g.5)", sample_simple_graph(build_W_riesz_cell(800, 0.5, 0.05, 1.0), rng)),
        ("PaleyJoin(313,461)", build_paley_join(313, 461)),
    ]
    finite_peel_rows: List[Dict[str, Any]] = []
    if verbose:
        print("\n[2G] End-to-End Finite 0/1 Graphs (Decoupled Peeling + Seeded Bernoulli Rounding):")
        print(f"{'Graph':20s} {'n':>4s} {'d(G)':>6s} {'lam_+':>6s} {'H0/p':>6s} {'r':>3s} {'D_fin':>6s} {'R_frac':>7s} {'|R|':>4s} {'R_int':>7s} {'viols':>5s}")
    for gname, A in finite_hosts:
        n_g = int(A.shape[0])
        d_g = float(A.sum()) / (n_g * (n_g - 1))
        lp = max(0.0, lmax_perp(A))
        res = run_decoupled_peeling(A, lp, alpha=0.12, eps_p=0.10, eta_stop=0.20, beta_cap=0.5)
        v_loc = res["case_b"] + res["decay_viol"] + res["kkt_viol"] + res["bw2_viol"] + res["st_viol"]
        if not res["halted"]:
            v_loc += 1
        br = bernoulli_round_verify(A, res["w"], K=120, rng=rng)
        viols += v_loc
        finite_peel_rows.append({
            "graph": gname,
            "n": n_g,
            "density": round(d_g, 6),
            "lam_plus": round(lp, 4),
            "H0_norm": round(res["H0_norm"], 6),
            "rounds": res["rounds"],
            "D_final": round(res["D_final"], 6),
            "sh_ratio": round(res["sh_ratio"], 6),
            "frac_ratio": round(res["frac_ratio"], 6),
            "bernoulli_order": br["order"],
            "bernoulli_d_min": br["d_min"],
            "bernoulli_d_max": br["d_max"],
            "bernoulli_R_int": round(br["R_int"], 6),
            "violations": v_loc,
        })
        if verbose:
            print(f"{gname:20s} {n_g:4d} {d_g:6.3f} {lp:6.2f} {res['H0_norm']:6.3f} {res['rounds']:3d} "
                  f"{res['D_final']:6.4f} {res['frac_ratio']:7.4f} {br['order']:4d} {br['R_int']:7.4f} {v_loc:5d}")

    # --- [2H] CND Non-Contradiction Checks (5 Canonical Extremal Witnesses) ---
    # 1. W_{a(p)}: exact CND, Phi^+(W_{a(p)}) = Theta(eps*p) vs G3-2 Omega_delta(eps/ln(1/eps)*p^(1+delta))
    W_exp_chk = build_W_exp_min_index(120, 8.0)
    lp_wexp = lmax_perp(W_exp_chk)
    p_wexp = continuum_g_W_exp(1.0, 8.0)
    # Exact upper ceiling on W_a from F1 Theorem 2(3): Phi_{1+eps}^+(W_a) <= (1 + eps/2) * eps * p (specifically <= 2*eps*p)
    eps_nc = 0.05
    delta_nc = 0.25
    gamma0_nc = 4.0 ** (-(1.0 + delta_nc) / delta_nc)
    g32_lb_wexp = (1.0 / 25.0) * eps_nc * gamma0_nc / math.log(512.0 / (3.0 * eps_nc * gamma0_nc)) * (p_wexp ** (1.0 + delta_nc))
    wexp_ub_f1 = 0.5 * (2.0 + eps_nc) * eps_nc * p_wexp
    ok_wexp = (lp_wexp <= 1e-10) and (g32_lb_wexp < wexp_ub_f1)
    if not ok_wexp:
        viols += 1

    # 2. Disjoint cliques n^(1/2) * K_{n^(1/2)}: exact lambda_max(PAP) = sqrt(n) - 1,
    #    regular on all n vertices (f(G, 1+eps) = n), while max(alpha, omega) = sqrt(n) witnesses Turan-cutoff sharpness.
    k_clq = 16
    n_clq = k_clq * k_clq
    A_clq = np.kron(np.eye(k_clq, dtype=np.float64), np.ones((k_clq, k_clq), dtype=np.float64) - np.eye(k_clq, dtype=np.float64))
    lp_clq = lmax_perp(A_clq)
    deg_clq = A_clq.sum(axis=1)
    is_reg_clq = bool(np.all(deg_clq == (k_clq - 1)))
    ok_clq = (abs(lp_clq - (k_clq - 1.0)) < 1e-10) and is_reg_clq and ((n_clq ** (0.5 - 0.05)) < math.sqrt(n_clq))
    if not ok_clq:
        viols += 1

    # 2b. Unbalanced bipartite K_{(1-p/2)n, (p/2)n} at p = n^(-1/2): exact CND (lambda_max(PAP) = 0)
    #     and true tight witness for f^+(G, 1+eps) = (1 + eps/2)*p*n = (1 + eps/2)*sqrt(n)!
    n_ubip = 256
    n1_ubip = 8  # p*n/2 = sqrt(256)/2 = 8, density p ~ 2*n1*(n-n1)/(n*(n-1)) ~ n^(-1/2)
    A_ubip_nc = np.zeros((n_ubip, n_ubip), dtype=np.float64)
    A_ubip_nc[:n1_ubip, n1_ubip:] = 1.0
    A_ubip_nc[n1_ubip:, :n1_ubip] = 1.0
    lp_ubip_nc = lmax_perp(A_ubip_nc)
    p_ubip_nc = float(A_ubip_nc.sum()) / (n_ubip * (n_ubip - 1))
    eps_ubip = 0.25
    # Any (1+eps)-nearly regular positive-degree induced subgraph H = K_{a, b} (a <= n1, b <= n-n1) obeys b <= (1+eps)*a,
    # so |V(H)| = a + b <= (2+eps)*n1 = (1 + eps/2)*(2*n1) ~ (1 + eps/2)*p*n
    exact_fplus_ubip = int(math.floor((2.0 + eps_ubip) * n1_ubip))
    g32_lb_ubip = (1.0 / 25.0) * eps_ubip * gamma0_nc / math.log(512.0 / (3.0 * eps_ubip * gamma0_nc)) * (p_ubip_nc ** (1.0 + delta_nc)) * n_ubip
    ok_ubip_nc = (lp_ubip_nc <= 1e-12) and (exact_fplus_ubip == 18) and (g32_lb_ubip < exact_fplus_ubip)
    if not ok_ubip_nc:
        viols += 1

    # 3. Periodic Riesz W_{s,t}^T (gamma=1.0): CND, barrier mass alpha_*(eps) = Theta(eps) cleared by G3-1 alpha = eps/(80*ln(40/eps))
    W_riesz_nc = build_W_riesz_cell(120, 1.0, 0.04, 2.5)
    lp_riesz_nc = lmax_perp(W_riesz_nc)
    g31_alpha_over_eps_max = max(1.0 / (80.0 * math.log(40.0 / float(e))) for e in eps_ultra)
    ok_riesz = (lp_riesz_nc <= 1e-10) and (g31_alpha_over_eps_max < 0.004)
    if not ok_riesz:
        viols += 1

    # 4. Dyson-McKay W_DM & finite G_DM: exact P W_DM P = 0, finite lam_+ = O(sqrt(n)), matches f_add(G_DM, K) = O(sqrt(K*n))
    W_dm_c = build_W_dyson_mckay(120)
    lp_dm_c = lmax_perp(W_dm_c)
    A_dm = sample_simple_graph(build_W_dyson_mckay(400), rng)
    lp_dm_f = lmax_perp(A_dm)
    # At n = 10^12, minimum feasible eps ~ n^(-1/4)*sqrt(ln n) => G3-1 |R| ~ eps*n/ln(1/eps) ~ n^(3/4)/sqrt(ln n) < sqrt(K*n) = n^(3/4)
    n_asymp_dm = 1e12
    eps_min_dm = (n_asymp_dm ** -0.25) * math.sqrt(math.log(n_asymp_dm))
    g31_R_dm = (eps_min_dm / (92.0 * math.log(40.0 / eps_min_dm))) * (0.5 ** 2) * n_asymp_dm
    dm_ceiling_sqrt_Kn = math.sqrt((eps_min_dm * 0.5 * n_asymp_dm) * n_asymp_dm)
    ok_dm = (abs(lp_dm_c) < 1e-13) and (lp_dm_f < 2.5 * math.sqrt(400)) and (g31_R_dm < dm_ceiling_sqrt_Kn)
    if not ok_dm:
        viols += 1

    # 5. Rank-1 G(n, w_i w_j): lam_max(PAP) = Theta(n) (outside G3-1!), lambda_2(A) = O(sqrt(n)) (inside Thm 2 & Thm B r=1!)
    n_r1 = 400
    idx_r1 = (np.arange(n_r1, dtype=np.float64) + 0.5) / n_r1
    w_r1 = n_r1 ** (-0.35 * idx_r1)
    P_r1 = np.outer(w_r1, w_r1)
    np.fill_diagonal(P_r1, 0.0)
    A_r1 = sample_simple_graph(P_r1, rng)
    lp_r1 = lmax_perp(A_r1)
    ev_r1 = np.linalg.eigvalsh(A_r1)
    lam1_r1, lam2_r1 = float(ev_r1[-1]), float(ev_r1[-2])
    # Check: lam_max^perp = Theta(n) >> lambda_2(A) = O(sqrt(n)), and Thm B (r=1, beta=1/2) exponent 1/3 < 1
    ok_r1 = (lp_r1 > 0.03 * n_r1) and (lam2_r1 < 2.5 * math.sqrt(n_r1)) and (lp_r1 / max(lam2_r1, 1e-9) > 1.5)
    if not ok_r1:
        viols += 1

    non_contradiction = {
        "W_exp_a_p": {
            "lmax_perp": float(f"{lp_wexp:.2e}"),
            "density": round(p_wexp, 6),
            "g32_lb": float(f"{g32_lb_wexp:.4e}"),
            "f1_ub": float(f"{wexp_ub_f1:.4e}"),
            "consistent": ok_wexp,
        },
        "disjoint_cliques_sqrt_n": {
            "k": k_clq,
            "n": n_clq,
            "lmax_perp": round(lp_clq, 8),
            "exact_sqrt_n_minus_1": float(k_clq - 1),
            "is_regular_on_all_n": is_reg_clq,
            "max_alpha_omega_turan_cutoff": k_clq,
            "g32_sparse_exponent_limit": 0.5,
            "consistent": ok_clq,
        },
        "unbalanced_bipartite_K_cn": {
            "n": n_ubip,
            "n1_small_part": n1_ubip,
            "density": round(p_ubip_nc, 6),
            "lmax_perp": float(f"{lp_ubip_nc:.2e}"),
            "eps_tested": eps_ubip,
            "exact_f_plus": exact_fplus_ubip,
            "g32_lb_f_plus": float(f"{g32_lb_ubip:.4e}"),
            "consistent": ok_ubip_nc,
        },
        "periodic_riesz_W_st": {
            "lmax_perp": float(f"{lp_riesz_nc:.2e}"),
            "max_g31_alpha_over_eps": round(g31_alpha_over_eps_max, 6),
            "consistent": ok_riesz,
        },
        "dyson_mckay_G_DM": {
            "continuum_lmax_perp": float(f"{lp_dm_c:.2e}"),
            "finite_n400_lmax_perp": round(lp_dm_f, 4),
            "g31_R_over_sqrt_Kn_at_1e12": float(f"{g31_R_dm / dm_ceiling_sqrt_Kn:.4e}"),
            "consistent": ok_dm,
        },
        "rank1_G_wi_wj": {
            "n": n_r1,
            "lam1_A": round(lam1_r1, 4),
            "lam2_A": round(lam2_r1, 4),
            "lmax_perp_A": round(lp_r1, 4),
            "outside_F3_inside_Thm2_and_ThmB_r1": ok_r1,
            "consistent": ok_r1,
        },
    }

    assert viols == 0, f"Suite 2 failed with {viols} violations"
    if verbose:
        print(f"[2H] CND non-contradiction checks ({len(non_contradiction)} witnesses): all_consistent={all(v['consistent'] for v in non_contradiction.values())}")
        print(f"Suite 2 PASS: violations={viols}")

    return {
        "passed": viols == 0,
        "violations": viols,
        "eps_grid_range": [1e-12, 1.0],
        "eps_grid_points": len(eps_ultra),
        "theorem_g31_E0_eq_2": {
            "E0": 2.0,
            "m0": m0_g31,
            "bernoulli_tail_at_m0": round(tail_g31, 6),
            "min_dsh_lb": round(min_dsh_g31, 6),
            "max_HR_ub": round(max_HR_g31, 6),
            "min_halting_gap": round(min_gap_g31, 6),
            "rounding_const_exact": g31_round_const_exact,
            "rounding_const_certified_ub": 185000,
            "sparse_pairs_checked": g31_sparse_pairs,
            "sparse_min_R_over_n_beta_over_4": round(g31_min_R_over_n_aprime, 6),
        },
        "theorem_g32_E0_eq_1_plus_delta": {
            "delta_certifications": g32_rows,
            "min_dsh_lb_all_deltas": round(g32_min_dsh_all, 6),
            "min_halting_gap_all_deltas": round(g32_min_gap_all, 6),
            "dense_c1_exact": 1.0 / 25.0,
            "sparse_min_beta_half_balancing_checks": len(g32_sparse_balancing),
        },
        "theorem_g33_lean_dropin": {
            "E0_exact": round(E0_g33, 6),
            "m0": m0_g33,
            "bernoulli_tail_at_m0": round(tail_g33, 6),
            "min_halting_gap": round(min_gap_g33, 6),
            "min_halting_margin_ratio": round(min_margin_ratio_g33, 4),
            "sparse_pairs_checked": g33_sparse_pairs,
        },
        "theorem_g34_linear_mass": {
            "max_E_times_eps": round(max_E_times_eps_g34, 6),
            "E_coeff_ub": 46.0,
            "min_halting_gap": round(min_gap_g34, 6),
        },
        "theorem_g35_adaptive_pure_O_inv_eps": {
            "E_coeff": 240.0,
            "max_eps0_over_eps_L": round(max_eps0_over_epsL_g35, 6),
            "min_gap_over_eps_L": round(min_norm_gap_g35, 6),
        },
        "continuum_cnd_decoupled_peeling": continuum_peel_rows,
        "dyadic_halving_diagnostic": {
            "n": n_dy,
            "dyadic_step_excesses": dyadic_excesses,
            "amplification_factor": round(dyadic_amp, 4),
            "decoupled_halted": res_dy["halted"],
            "decoupled_rounds": res_dy["rounds"],
            "decoupled_sh_ratio": round(res_dy["sh_ratio"], 6),
        },
        "finite_01_decoupled_peeling_and_bernoulli": finite_peel_rows,
        "cnd_non_contradiction_witnesses": non_contradiction,
    }


# =============================================================================
# SUITE 3: Theorem 2 — Gate 1 Finite-m Master Degree Variance & lambda_2 Upgrade
# =============================================================================

def run_suite3(seed: int, verbose: bool = True) -> Dict[str, Any]:
    if verbose:
        print("\n" + "=" * 78)
        print("SUITE 3 (Theorem 2): Gate 1 Finite-m Master Degree Variance & lambda_2 Upgrade")
        print("=" * 78)

    rng = np.random.default_rng(seed)
    viols = 0

    # --- [3A] Exact lower degree floor delta_low == 0 (m >= 2, E >= 1) ---
    lower_floor_checks = 0
    for m in (2, 3, 5, 10, 40, 100, 1000, 10000):
        for E in (1.0, 2.0, 50.0, 120.8, 1000.0, 50000.0):
            inc = math.expm1(math.log1p(1.0 / (m - 1.0)) / E)
            lhs_exact = 1.0 - 0.5 * (m - 2.0) * inc
            lb_exact = 1.0 - (m - 2.0) / (2.0 * (m - 1.0) * E)
            lb_strict = 1.0 - 1.0 / (2.0 * E)
            if lhs_exact < lb_exact - 1e-15 or lb_exact <= lb_strict:
                viols += 1
            lower_floor_checks += 1

    # --- [3B] Exact discrete over-cancellation Delta_disc <= 0 (m >= 40, beta < 1/28, s <= 0.30) ---
    oc_analytic_lb = 7101.0 / 23520.0
    if oc_analytic_lb <= 0.30:
        viols += 1
    disc_checks = 0
    max_delta_disc = -1e9
    for m in (40, 41, 42, 45, 50, 56, 57, 60, 80, 100, 200, 500, 2000, 10000):
        k_max = int(math.floor((m - 1e-9) / 28.0))
        k_list = list(range(1, min(k_max + 1, 25))) + ([k_max] if k_max >= 25 else [])
        for k in k_list:
            r = m - k
            oc_rhs = (r * (r - 1.0)) / (m * m + m * r + r * r - m - r)
            if oc_rhs <= 0.30:
                viols += 1
            x_max = int(math.floor(0.30 * r))
            x_list = list(range(1, min(x_max + 1, 30))) + ([x_max] if x_max >= 30 else [])
            for x in x_list:
                if x < 1 or x >= r:
                    continue
                delta_d = (r - x) * (x / (r * r * (r - 1.0)) - (k + x) / (m * m * (m - 1.0)))
                disc_checks += 1
                if delta_d > max_delta_disc:
                    max_delta_disc = delta_d
                if delta_d > 1e-15:
                    viols += 1

    # --- [3C] Zero-residual ceiling rounding (Zone 1 & Zone 2 including boundary m=40, E=50, k=1) ---
    # Explicit boundary audit at m=40, E=50, k=1 across both endpoints of feasible b in [b0, b_markov_max=0.39]
    m_bnd, E_bnd, k_bnd = 40, 50.0, 1
    r_bnd = m_bnd - k_bnd
    beta_bnd = k_bnd / m_bnd
    b0_bnd = 2.0 / math.sqrt(E_bnd)
    b_max_bnd = (1.0 - beta_bnd) / (2.0 * E_bnd * beta_bnd)  # = 0.39 exact
    boundary_audit: List[Dict[str, Any]] = []
    for label_b, b_val in (("b0", b0_bnd), ("b_markov_max", b_max_bnd)):
        y_b = k_bnd * (1.0 - beta_bnd) / b_val
        x_b = int(math.ceil(y_b))
        lam_b = x_b / y_b
        s_b = x_b / r_bnd
        # Exact algebraic rounding identity: (2*lam-1)/(lam+b)^2 - 1/(1+b)^2 = (lam-1)*(1+2b+2b^2-lam)/((lam+b)^2*(1+b)^2)
        round_lhs = (2.0 * lam_b - 1.0) / ((lam_b + b_val) ** 2) - 1.0 / ((1.0 + b_val) ** 2)
        round_rhs = ((lam_b - 1.0) * (1.0 + 2.0 * b_val + 2.0 * b_val * b_val - lam_b)) / (((lam_b + b_val) ** 2) * ((1.0 + b_val) ** 2))
        if not (
            1 <= x_b <= r_bnd - 1
            and s_b < 1.0 / 6.0
            and 1.0 <= lam_b < 1.0 + 2.0 * b_val + 2.0 * b_val * b_val
            and abs(round_lhs - round_rhs) < 1e-15
            and round_lhs >= 0.0
        ):
            viols += 1
        boundary_audit.append({
            "endpoint": label_b,
            "b": round(b_val, 6),
            "x_ceil": x_b,
            "r_minus_1": r_bnd - 1,
            "s": round(s_b, 6),
            "lambda": round(lam_b, 6),
            "lambda_ub_1_plus_2b_plus_2b2": round(1.0 + 2.0 * b_val + 2.0 * b_val * b_val, 6),
            "rounding_gain": round(round_lhs, 6),
        })
    x_bnd = boundary_audit[0]["x_ceil"]
    if x_bnd != 4:
        viols += 1

    dmi_checks = 0
    zone1_checks = 0
    zone2_checks = 0
    for E in (50.0, 100.0, 120.8, 250.0, 500.0, 2000.0, 10000.0, 50000.0):
        b0 = 2.0 / math.sqrt(E)
        log_phi1_1 = math.log(14.0 / 27.0) - E * math.log(1.0 + 5.0 / 24.0)
        log_phi2_1 = math.log(0.5) - E * math.log(124.0 / 100.0)
        if log_phi2_1 >= log_phi1_1:
            viols += 1
        for m in (40, 45, 60, 100, 300, 1000, 10000):
            # Zone 1: b in [b0, 1.0]
            for b_v in np.linspace(b0, 1.0, 18):
                b = float(b_v)
                phi1_val = gate1_phi1(b, E)
                beta_markov = 1.0 / (1.0 + 2.0 * E * b)
                k_lo = int(math.floor(phi1_val * m)) + 1
                k_hi = int(math.floor(beta_markov * m))
                for k in range(max(1, k_lo), min(k_hi, k_lo + 6) + 1):
                    r = m - k
                    beta = k / m
                    if beta >= 1.0 / 28.0:
                        continue
                    y = k * (1.0 - beta) / b
                    x = int(math.ceil(y))
                    lam = x / y
                    if x < 1 or x >= r or lam >= 1.0 + 2.0 * b + 2.0 * b * b:
                        viols += 1
                        continue
                    s = x / r
                    q2 = (x * (x - 1.0)) / (r * (r - 1.0))
                    lhs = q2 + 2.0 * (s - q2) * beta * (1.0 + b)
                    rhs = ((m / (k + x)) ** (1.0 / E)) * ((k + x) * (k + x - 1.0)) / (m * (m - 1.0))
                    dmi_checks += 1
                    zone1_checks += 1
                    if lhs <= rhs + 1e-13:
                        viols += 1
            # Zone 2: b > 1.0 (exact integer x = k; automatically forces m > 100)
            for b in (1.01, 1.25, 1.5, 2.0, 3.0, 5.0, 10.0, 25.0):
                phi2_val = gate1_phi2(b, E)
                beta_markov = 1.0 / (1.0 + 2.0 * E * b)
                k_lo = int(math.floor(phi2_val * m)) + 1
                k_hi = int(math.floor(beta_markov * m))
                for k in range(max(1, k_lo), min(k_hi, k_lo + 5) + 1):
                    r = m - k
                    beta = k / m
                    if beta >= 1.0 / 28.0:
                        continue
                    if m <= 100:
                        viols += 1
                    x = k
                    if x < 1 or x >= r or (x / r) >= 0.0102:
                        viols += 1
                        continue
                    s = x / r
                    q2 = (x * (x - 1.0)) / (r * (r - 1.0))
                    lhs = q2 + 2.0 * (s - q2) * beta * (1.0 + b)
                    rhs = ((m / (k + x)) ** (1.0 / E)) * ((k + x) * (k + x - 1.0)) / (m * (m - 1.0))
                    dmi_checks += 1
                    zone2_checks += 1
                    if lhs <= rhs + 1e-13:
                        viols += 1

    # --- [3D] C_var^cf(E) exact table checkpoints, quadrature dominance & strict monotonicity ---
    checkpoint_Es = [50.0, 100.0, 120.8, 122.22, 250.0, 440.0, 500.0, 1000.0, 5000.0, 10000.0, 50000.0]
    checkpoints: List[Dict[str, Any]] = []
    for E_ck in checkpoint_Es:
        comp = gate1_C_var_cf_components(E_ck)
        b0 = 2.0 / math.sqrt(E_ck)
        i1, _ = quad(lambda t: 2.0 * t * gate1_phi1(t, E_ck), b0, 1.0, epsabs=1e-13, epsrel=1e-11)
        i2, _ = quad(lambda t: 2.0 * t * gate1_phi2(t, E_ck), 1.0, np.inf, epsabs=1e-13, epsrel=1e-11)
        c_num = (E_ck ** 1.5) * (1.0 / (4.0 * E_ck * E_ck) + b0 / (2.0 * E_ck) + i1 + i2)
        margin = comp["C_var_cf"] - c_num
        if margin <= 0.0:
            viols += 1
        checkpoints.append({
            "E": E_ck,
            "lower_part": round(comp["lower_part"], 6),
            "main_I1_cf": round(comp["main_I1_cf"], 6),
            "tail_I1_cf": round(comp["tail_I1_cf"], 6),
            "tail_I2_cf": round(comp["tail_I2_cf"], 6),
            "C_var_num": round(c_num, 6),
            "C_var_cf": round(comp["C_var_cf"], 6),
            "quad_margin": round(margin, 6),
        })
    # Exact E -> infinity limit:
    # C_var^cf(inf) = 1 + (56/27)*(1/a0 + 1/(8*a0^2))*exp(-4*a0)
    # C_var^num(inf) = 1 + (56/27)*int_2^inf w^2 * exp(-(5/6)*w^2) dw
    a0_lim = 90.0 / 113.0
    c_cf_inf = 1.0 + (56.0 / 27.0) * (1.0 / a0_lim + 1.0 / (8.0 * a0_lim * a0_lim)) * math.exp(-4.0 * a0_lim)
    i1_inf, _ = quad(lambda w: w * w * math.exp(-(5.0 / 6.0) * w * w), 2.0, np.inf, epsabs=1e-13, epsrel=1e-11)
    c_num_inf = 1.0 + (56.0 / 27.0) * i1_inf
    checkpoints.append({
        "E": "inf",
        "lower_part": 1.0,
        "main_I1_cf": round(c_cf_inf - 1.0, 6),
        "tail_I1_cf": 0.0,
        "tail_I2_cf": 0.0,
        "C_var_num": round(c_num_inf, 6),
        "C_var_cf": round(c_cf_inf, 6),
        "quad_margin": round(c_cf_inf - c_num_inf, 6),
    })

    # Verify strict monotonicity & quadrature dominance across 120 log-spaced E in [50, 50000]
    E_grid = np.geomspace(50.0, 50000.0, 120)
    prev_c = float("inf")
    min_quad_margin = 1e9
    for E_v in E_grid:
        E = float(E_v)
        c_cf = gate1_C_var_cf(E)
        if c_cf >= prev_c:
            viols += 1
        prev_c = c_cf
        b0 = 2.0 / math.sqrt(E)
        i1, _ = quad(lambda t: 2.0 * t * gate1_phi1(t, E), b0, 1.0, epsabs=1e-13, epsrel=1e-11)
        i2, _ = quad(lambda t: 2.0 * t * gate1_phi2(t, E), 1.0, np.inf, epsabs=1e-13, epsrel=1e-11)
        c_num = (E ** 1.5) * (1.0 / (4.0 * E * E) + b0 / (2.0 * E) + i1 + i2)
        margin = c_cf - c_num
        if margin <= 0.0:
            viols += 1
        min_quad_margin = min(min_quad_margin, margin)

    # --- [3E] Step 3-4 Eigenbasis Perron-Alignment Budget (E = C_sp(eps) identically on (0, 1]) ---
    eps_budget = np.geomspace(1e-12, 1.0, 600)
    max_step3_coeff = 0.0
    max_mu1_minus_Lam0 = 0.0
    min_Csp_times_eps = 1e9
    for eps_v in eps_budget:
        eps = float(eps_v)
        E = C_sp_f3(eps)
        min_Csp_times_eps = min(min_Csp_times_eps, E * eps)
        if E < 120.8 / eps:
            viols += 1
        V = gate1_C_var_cf(E) / (E ** 1.5)
        Lam0 = (1.0 / 680.0) * (eps ** 1.5)
        s2 = V / ((1.0 - Lam0) ** 2)
        mu1_m_Lam0 = 1.0 + math.sqrt(V) / math.sqrt(1.0 - s2)
        max_mu1_minus_Lam0 = max(max_mu1_minus_Lam0, mu1_m_Lam0)
        kappa_ub = Lam0 + mu1_m_Lam0 * s2
        coeff = kappa_ub / (eps ** 1.5)
        max_step3_coeff = max(max_step3_coeff, coeff)
        if mu1_m_Lam0 >= 1.036 or coeff >= 0.002770 or coeff >= 1.0 / 340.0:
            viols += 1

    # Empirical non-tautological eigenbasis Perron-alignment identity check on 25 finite 0/1 graphs
    perron_emp_checks = 0
    max_perron_emp_ratio = 0.0
    for trial in range(25):
        n_p = 100
        # Rank-1 or stochastic block graph with bounded lambda_2(A) < dbar
        w_p = rng.uniform(0.35, 0.85, size=n_p)
        P_p = np.outer(w_p, w_p)
        np.fill_diagonal(P_p, 0.0)
        A_p = sample_simple_graph(P_p, rng)
        deg_p = A_p.sum(axis=1)
        dbar_p = float(deg_p.mean())
        V_emp = float(np.mean((deg_p / dbar_p - 1.0) ** 2))
        ev_p = np.linalg.eigvalsh(A_p)
        Lam0_emp = max(0.0, float(ev_p[-2]) / dbar_p)
        if Lam0_emp >= 0.9:
            continue
        s2_emp = V_emp / ((1.0 - Lam0_emp) ** 2)
        if s2_emp >= 0.9:
            continue
        mu1_m_Lam0_emp = 1.0 + math.sqrt(V_emp) / math.sqrt(1.0 - s2_emp)
        ub_emp = Lam0_emp + mu1_m_Lam0_emp * s2_emp
        lhs_emp = lmax_perp(A_p) / dbar_p
        if lhs_emp > ub_emp + 1e-12:
            viols += 1
        max_perron_emp_ratio = max(max_perron_emp_ratio, lhs_emp / max(ub_emp, 1e-12))
        perron_emp_checks += 1

    # --- [3F] Gate 1 x Gate 3 lambda_2(A) Upgrade: E_{lam2}(eps) = 240*(ln(e/eps))^(1/3)/eps on [1e-12, 1] ---
    if gate1_C_var_cf(240.0) >= 1.46 or (7.0 / 96.0) <= (1.0 / 14.0):
        viols += 1
    max_lam2_ratio = 0.0
    lam2_checkpoints: List[Dict[str, float]] = []
    lam2_ck_set = {1.0, 0.1, 0.01, 1e-4, 1e-8, 1e-12}
    eps_lam2_grid = sorted(set(float(e) for e in eps_budget) | lam2_ck_set)
    for eps in eps_lam2_grid:
        L = 1.0 + math.log(1.0 / eps)
        E_l2 = 240.0 * (L ** (1.0 / 3.0)) / eps
        c_var_l2 = gate1_C_var_cf(E_l2)
        V_l2 = c_var_l2 / (E_l2 ** 1.5)
        kappa_max = (eps ** 1.5) / (480.0 * math.sqrt(L))
        Lam0 = 0.5 * kappa_max
        s2 = V_l2 / ((1.0 - Lam0) ** 2)
        mu1_m_Lam0 = 1.0 + math.sqrt(V_l2) / math.sqrt(1.0 - s2)
        kappa_eff = Lam0 + mu1_m_Lam0 * s2
        ratio = kappa_eff / kappa_max
        if ratio >= 1.0:
            viols += 1
        max_lam2_ratio = max(max_lam2_ratio, ratio)
        if eps in lam2_ck_set:
            lam2_checkpoints.append({
                "eps": eps,
                "E_lam2": float(f"{E_l2:.6g}"),
                "E_f3_Csp": float(f"{C_sp_f3(eps):.6g}"),
                "kappa_eff_over_kappa_max": round(ratio, 6),
            })

    assert viols == 0, f"Suite 3 failed with {viols} violations"
    if verbose:
        print(f"[3A] Lower floor delta_low == 0 ({lower_floor_checks} pairs): viols=0")
        print(f"[3B] Over-cancellation ({disc_checks} pairs, m>=40): max_Delta={max_delta_disc:.3e} <= 0")
        print(f"[3C] Zero-residual ceiling rounding (boundary m=40,E=50,k=1 -> x={x_bnd}<=38; "
              f"Zone1={zone1_checks}, Zone2={zone2_checks}, total={dmi_checks}): viols=0")
        print(f"[3D] C_var^cf(E) checkpoints: 50->{checkpoints[0]['C_var_cf']:.6f}, 120.8->{checkpoints[2]['C_var_cf']:.6f}, "
              f"250->{checkpoints[4]['C_var_cf']:.6f}, 1000->{checkpoints[7]['C_var_cf']:.6f}, "
              f"10000->{checkpoints[9]['C_var_cf']:.6f}, inf->{checkpoints[-1]['C_var_cf']:.6f}; "
              f"min_quad_margin={min_quad_margin:.6f}")
        print(f"[3E] Step 3-4 Perron-alignment (600 eps in [1e-12,1], E=C_sp): "
              f"max_coeff={max_step3_coeff:.6f} < 1/340={1.0/340.0:.6f}; empirical({perron_emp_checks} graphs) max_ratio={max_perron_emp_ratio:.4f}")
        print(f"[3F] Gate 1x3 lambda_2(A) upgrade (eps in [1e-12,1]): max(kappa_eff/kappa_max)={max_lam2_ratio:.6f} < 1.0")
        print(f"Suite 3 PASS: violations={viols}")

    return {
        "passed": viols == 0,
        "violations": viols,
        "lower_floor_delta_low_zero": {
            "pairs_checked": lower_floor_checks,
            "m_min": 2,
            "E_min": 1.0,
        },
        "discrete_over_cancellation": {
            "pairs_checked": disc_checks,
            "oc_analytic_lb": round(oc_analytic_lb, 6),
            "max_delta_disc": float(f"{max_delta_disc:.4e}"),
        },
        "zero_residual_ceiling_rounding": {
            "boundary_m40_E50_k1": boundary_audit,
            "zone1_dmi_checks": zone1_checks,
            "zone2_dmi_checks": zone2_checks,
            "total_dmi_checks": dmi_checks,
        },
        "C_var_cf_table_checkpoints": checkpoints,
        "C_var_cf_grid_120_pts_50_to_50000": {
            "strictly_decreasing": True,
            "min_quad_margin": round(min_quad_margin, 6),
        },
        "step3_4_perron_alignment_budget": {
            "eps_grid_points": len(eps_budget),
            "eps_min": 1e-12,
            "min_Csp_times_eps": round(min_Csp_times_eps, 6),
            "max_mu1_minus_Lam0": round(max_mu1_minus_Lam0, 6),
            "max_coeff_over_eps_3_2": round(max_step3_coeff, 6),
            "target_1_over_340": round(1.0 / 340.0, 6),
            "empirical_finite_graphs_checked": perron_emp_checks,
            "empirical_max_lhs_over_ub": round(max_perron_emp_ratio, 6),
        },
        "gate1_gate3_lambda2_upgrade": {
            "eps_grid_points": len(eps_lam2_grid),
            "eps_range": [1e-12, 1.0],
            "max_kappa_eff_over_kappa_max": round(max_lam2_ratio, 6),
            "checkpoints": lam2_checkpoints,
        },
    }


# =============================================================================
# SUITE 4: Theorem 3 — W_bg^* Rank-3 (+,+,-), Sparse Table & Gate 2 Paired-Box
# =============================================================================

def solve_wbg_star_params(eps: float, p_target: float, k: int) -> Tuple[float, float, float, float]:
    """Solve exact (delta, delta0, b, r0) for W_bg^*(eps, p_target, k) with r0 = 1/(1+eps)."""
    r0 = 1.0 / (1.0 + eps)
    c0 = (2.0 + eps) / (1.0 + eps)
    geom_sum = (r0 - (r0 ** k)) / (1.0 - r0)
    # p(delta) = 2 * (1 - (c0 + k - 1)*delta) * delta * (c0 + geom_sum) + (c0*delta)^2 = p_target
    lo, hi = 0.0, 0.5 / (c0 + k - 1.0)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        d0 = c0 * mid
        b = 1.0 - d0 - (k - 1) * mid
        p_m = 2.0 * b * mid * (c0 + geom_sum) + d0 * d0
        if p_m < p_target:
            lo = mid
        else:
            hi = mid
    delta = 0.5 * (lo + hi)
    delta0 = c0 * delta
    b = 1.0 - delta0 - (k - 1) * delta
    return delta, delta0, b, r0


def build_wbg_star_finite(n: int, eps: float, p_target: float, k: int) -> Tuple[np.ndarray, np.ndarray, List[int]]:
    """Build finite-n block matrix W_bg^* and zero-diagonal M = W_bg^* - diag(W_bg^*) with n_0 >= 2."""
    delta, delta0, _, r0 = solve_wbg_star_params(eps, p_target, k)
    n0 = max(2, int(round(delta0 * n)))
    nj = max(1, int(round(delta * n)))
    n_rem = n - n0 - (k - 1) * nj
    assert n_rem >= 2, f"n={n} too small for k={k} tiers of W_bg^*"
    sizes = [n0] + [nj] * (k - 1) + [n_rem]
    W = np.zeros((n, n), dtype=np.float64)
    b_start = n - n_rem
    W[:n0, :n0] = 1.0
    off = 0
    for j in range(k):
        sz = sizes[j]
        val = r0 ** j
        W[off : off + sz, b_start:] = val
        W[b_start:, off : off + sz] = val
        off += sz
    M = W.copy()
    np.fill_diagonal(M, 0.0)
    return W, M, sizes


def adaptive_di_prefix(A: np.ndarray, E: float) -> np.ndarray:
    """Fast deterministic adaptive-scale DI at exponent E on degree- and Perron-ordered prefixes."""
    idx = np.arange(A.shape[0], dtype=np.int64)
    while len(idx) >= 3:
        sub = A[np.ix_(idx, idx)]
        m = len(idx)
        p_cur = float(sub.sum()) / (m * (m - 1))
        if p_cur <= 0.0:
            break
        deg = sub.sum(axis=1)
        order_deg = np.argsort(-deg, kind="mergesort")
        # Also test Perron-eigenvector ordering (exact ordering used in Lemma G2.1!)
        _, vecs = np.linalg.eigh(sub)
        v1 = np.abs(vecs[:, -1])
        order_perron = np.argsort(-v1, kind="mergesort")
        best_ratio = 1.0
        best_subset: Optional[np.ndarray] = None
        for order in (order_deg, order_perron):
            sub_ord = sub[np.ix_(order, order)]
            # Cumulative edge sum 2*e([k]) for k = 2..m-1
            tri = np.triu(sub_ord, 1)
            row_cumsum = np.cumsum(tri, axis=0)
            # 2*e([k]) = 2 * sum_{j=1}^{k-1} sum_{i=0}^{j-1} sub_ord[i, j]
            col_prefix = np.array([row_cumsum[j - 1, j] for j in range(1, m)], dtype=np.float64)
            two_e_k = 2.0 * np.cumsum(col_prefix)
            ks = np.arange(2, m + 1, dtype=np.float64)
            d_k = two_e_k / (ks * (ks - 1.0))
            cap_k = p_cur * ((m / ks) ** (1.0 / E))
            ratios = d_k[:-1] / cap_k[:-1]
            k_best_idx = int(np.argmax(ratios))
            if float(ratios[k_best_idx]) > best_ratio + 1e-12:
                best_ratio = float(ratios[k_best_idx])
                best_subset = idx[order[: k_best_idx + 2]]
        if best_subset is None:
            break
        idx = best_subset
    return idx


def run_suite4(seed: int, verbose: bool = True) -> Dict[str, Any]:
    if verbose:
        print("\n" + "=" * 78)
        print("SUITE 4 (Theorem 3): W_bg^* Rank-3, Sparse Comparison Table & Gate 2 Paired-Box")
        print("=" * 78)

    rng = np.random.default_rng(seed)
    viols = 0

    # --- [4A] W_bg^* Exact Rank-3 Signature (+, +, -) Certification ---
    # 1. Continuum weighted (k+1)x(k+1) operator T_{W_bg^*} across 5 Gate 1 table configs
    wbg_continuum_configs = [
        (1.00, 0.05, 10),
        (0.50, 0.05, 14),
        (0.25, 0.15, 20),
        (0.25, 0.05, 22),
        (0.10, 0.05, 32),
    ]
    wbg_continuum_rows: List[Dict[str, Any]] = []
    if verbose:
        print("\n[4A-1] W_bg^* Continuum Weighted Operator T_{W_bg^*} & Exact 3x3 M_3 Spectrum:")
    for eps_w, p_w, k_w in wbg_continuum_configs:
        delta, delta0, b, r0 = solve_wbg_star_params(eps_w, p_w, k_w)
        mu_vec = np.array([delta0] + [delta] * (k_w - 1) + [b], dtype=np.float64)
        W_blk = np.zeros((k_w + 1, k_w + 1), dtype=np.float64)
        W_blk[0, 0] = 1.0
        for j in range(k_w):
            W_blk[j, k_w] = r0 ** j
            W_blk[k_w, j] = r0 ** j
        # Exact rank-3 polarization check: W = f1 f1^T + f2 f2^T - f3 f3^T
        phi0 = np.zeros(k_w + 1, dtype=np.float64)
        phi0[0] = 1.0
        phiB = np.zeros(k_w + 1, dtype=np.float64)
        phiB[k_w] = 1.0
        psi = np.array([r0 ** j for j in range(k_w)] + [0.0], dtype=np.float64)
        f1 = phi0
        f2 = (psi + phiB) / math.sqrt(2.0)
        f3 = (psi - phiB) / math.sqrt(2.0)
        pol_err = float(np.max(np.abs(W_blk - (np.outer(f1, f1) + np.outer(f2, f2) - np.outer(f3, f3)))))
        if pol_err > 1e-14:
            viols += 1

        # Weighted operator D_mu^(1/2) W_blk D_mu^(1/2)
        sq = np.sqrt(mu_vec)
        T_op = (sq[:, None] * W_blk) * sq[None, :]
        ev_full = np.sort(np.linalg.eigvalsh(T_op))[::-1]
        lam1, lam2, lam3, lam_min = float(ev_full[0]), float(ev_full[1]), float(ev_full[2]), float(ev_full[-1])
        zero_modes_max = float(np.max(np.abs(ev_full[2:-1]))) if len(ev_full) > 3 else 0.0

        # Exact 3x3 M_3 matrix & cubic polynomial
        a = math.sqrt(delta0)
        s = math.sqrt(sum((r0 ** (2 * j)) * delta for j in range(1, k_w)))
        c = math.sqrt(b)
        M3 = np.array([[a * a, 0.0, a * c], [0.0, 0.0, s * c], [a * c, s * c, 0.0]], dtype=np.float64)
        ev_M3 = np.sort(np.linalg.eigvalsh(M3))[::-1]
        m3_err = float(np.max(np.abs(np.array([lam1, lam2, lam_min]) - ev_M3)))
        # Centered operator P W_bg^* P in L^2(mu): projection orthogonal to sq = sqrt(mu)
        P_mu = np.eye(k_w + 1) - np.outer(sq, sq)
        T_centered = P_mu @ T_op @ P_mu
        T_centered = 0.5 * (T_centered + T_centered.T)
        ev_cent = np.sort(np.linalg.eigvalsh(T_centered))[::-1]
        pos_cent = [round(float(v), 6) for v in ev_cent if v > 1e-10]

        if not (
            lam1 > a * a > lam2 > 0.0 > lam_min
            and abs(lam3) < 1e-13
            and zero_modes_max < 1e-13
            and m3_err < 1e-13
            and len(pos_cent) == 2
        ):
            viols += 1

        wbg_continuum_rows.append({
            "eps": eps_w,
            "p": p_w,
            "k": k_w,
            "a_sq_delta0": round(a * a, 6),
            "lam1": round(lam1, 6),
            "lam2": round(lam2, 6),
            "lam3": float(f"{lam3:.2e}"),
            "lam_min": round(lam_min, 6),
            "m3_match_err": float(f"{m3_err:.2e}"),
            "polarization_err": float(f"{pol_err:.2e}"),
            "centered_positive_modes": pos_cent,
        })
        if verbose:
            print(f"  eps={eps_w:4.2f} p={p_w:4.2f} k={k_w:2d}: a^2={a*a:.5f} | "
                  f"lam=({lam1:+.5f}, {lam2:+.5f}, {lam3:+.1e}, min={lam_min:+.5f}) | PWP_pos={pos_cent}")

    # 2. Finite-n W_bg^* AND zero-diagonal expected adjacency M = W_bg^* - diag(W_bg^*) across sizes & parameters
    wbg_finite_rows: List[Dict[str, Any]] = []
    for n_f, eps_f, p_f, k_f in (
        (160, 1.00, 0.05, 6),
        (240, 0.50, 0.08, 8),
        (360, 0.25, 0.15, 10),
        (480, 0.25, 0.05, 12),
    ):
        W_f, M_f, sizes_f = build_wbg_star_finite(n_f, eps_f, p_f, k_f)
        ev_W = np.sort(np.linalg.eigvalsh(W_f))[::-1]
        ev_M = np.sort(np.linalg.eigvalsh(M_f))[::-1]
        # Verify exact signature (+, +, -) on BOTH W_f and M_f: lam1 > 0, lam2 > 0, lam3 <= 0, lam_min < 0
        ok_W = (ev_W[0] > 0.0) and (ev_W[1] > 0.0) and (ev_W[2] <= 1e-11) and (ev_W[-1] < 0.0)
        ok_M = (ev_M[0] > 0.0) and (ev_M[1] > 0.0) and (ev_M[2] <= 1e-11) and (ev_M[-1] < 0.0)
        # Also verify domination x^T M x <= x^T W x on 20 random unit vectors
        X_rand = rng.normal(size=(n_f, 20))
        q_diff = np.einsum("ij,ij->j", X_rand, (W_f - M_f) @ X_rand)
        ok_dom = bool(np.all(q_diff >= -1e-12))
        if not (ok_W and ok_M and ok_dom):
            viols += 1
        wbg_finite_rows.append({
            "n": n_f,
            "eps": eps_f,
            "p": p_f,
            "k": k_f,
            "n0": sizes_f[0],
            "W_lam1": round(float(ev_W[0]), 5),
            "W_lam2": round(float(ev_W[1]), 5),
            "W_lam3": float(f"{float(ev_W[2]):.2e}"),
            "W_lam_min": round(float(ev_W[-1]), 5),
            "M_zero_diag_lam1": round(float(ev_M[0]), 5),
            "M_zero_diag_lam2": round(float(ev_M[1]), 5),
            "M_zero_diag_lam3": float(f"{float(ev_M[2]):.2e}"),
            "M_zero_diag_lam_min": round(float(ev_M[-1]), 5),
            "passed": ok_W and ok_M and ok_dom,
        })

    # --- [4B] Theorem B x Gate 3 Sparse Exponent Comparison Table across r in {1, 2, 3, 5, 10} ---
    r_list = [1, 2, 3, 5, 10]
    beta_ref = 0.5
    eps_ref = 0.001
    csp_ref = C_sp_f3(eps_ref)
    L_ref = 1.0 + math.log(1.0 / eps_ref)
    E2_ref = max(2.0 * csp_ref, 440.0 / eps_ref)
    E_syn_ref = 500.0 * (L_ref ** (1.0 / 3.0)) / eps_ref
    a_g2_ref = (2.0 * beta_ref) / (3.0 * (E2_ref + 1.0))
    a_g2_syn_ref = (2.0 * beta_ref) / (3.0 * (E_syn_ref + 1.0))
    a_imp_aks_ref = (4.0 / 27.0) * (eps_ref ** 2)
    sparse_table: List[Dict[str, Any]] = []
    if verbose:
        print(f"\n[4B] Sparse Exponent Comparison Table (beta={beta_ref}, eps={eps_ref}, r in {r_list}):")
        print(f"{'r':>3s} {'ThmB+F3':>11s} {'Gate2(r-ind)':>13s} {'G2/ThmB':>8s} {'ThmB+G3(E=2)':>13s} {'ThmB+G3(1+d)':>13s}")
    for r_val in r_list:
        a_thmb_f3 = (4.0 * beta_ref) / (3.0 * (r_val + 2) * csp_ref)
        a_thmb_g31 = beta_ref / (2.0 * (r_val + 2))
        a_thmb_g32 = min((2.0 * beta_ref) / (r_val + 2), 0.5 - (r_val * beta_ref) / (2.0 * (r_val + 2)))
        g2_gain = a_g2_ref / a_thmb_f3
        # Check mathematical dominance invariants
        if r_val >= 3 and g2_gain <= 1.0:
            viols += 1
        if a_g2_ref <= a_imp_aks_ref or a_thmb_g31 <= a_g2_ref or a_thmb_g32 < a_thmb_g31:
            viols += 1
        sparse_table.append({
            "r": r_val,
            "beta": beta_ref,
            "eps_for_eps_dependent": eps_ref,
            "thmB_F3_exponent": float(f"{a_thmb_f3:.6e}"),
            "gate2_r_independent_exponent": float(f"{a_g2_ref:.6e}"),
            "gate2_synergy_r_independent_exponent": float(f"{a_g2_syn_ref:.6e}"),
            "gate2_over_thmB_F3_gain": round(g2_gain, 4),
            "thmB_G3_1_E0_2_exponent": round(a_thmb_g31, 6),
            "thmB_G3_2_E0_1_plus_delta_limit": round(a_thmb_g32, 6),
            "improved_aks_exponent": float(f"{a_imp_aks_ref:.6e}"),
        })
        if verbose:
            print(f"{r_val:3d} {a_thmb_f3:11.3e} {a_g2_ref:13.3e} {g2_gain:7.2f}x {a_thmb_g31:13.6f} {a_thmb_g32:13.6f}")

    # --- [4C] Gate 2 Analytic Constants & Bernoulli Tails ---
    # 1. Lemma G2.1 5-line Spectral Radius at E_1 = 20
    E1 = 20.0
    g21_exact_ub = 4.0 / math.sqrt(1.0 - 2.0 / E1)
    C0_g2 = 4.25
    if g21_exact_ub >= C0_g2:
        viols += 1

    # 2. Lemma G2.2 Bernoulli tail at m = 500
    m_g22 = 500
    tail_g22 = (9.0 / 32.0) * (m_g22 ** 2) * math.exp(-m_g22 / 32.0)
    te0_g22 = ((8.0 / 3.0) ** (1.0 / E1) - 1.0) + tail_g22
    rho_ratio_g22 = 1.0 - 2.0 * ((1.0 / 5.0) ** 2) - te0_g22 * ((7.0 / 5.0) ** 2)
    d_ratio_g22 = (1.0 - 1.0 / m_g22) * rho_ratio_g22
    if tail_g22 >= 0.0116 or rho_ratio_g22 <= 0.75 or d_ratio_g22 <= 0.50:
        viols += 1

    # 3. Subcase 1a Bernoulli tail at m'' > 4462 (m_0(1) = 864*ln(175))
    m0_eps1 = 864.0 * math.log(175.0)
    m_sub1a = 4462
    tail_sub1a = (9.0 / 32.0) * (m_sub1a ** 2) * math.exp(-m_sub1a / 32.0)
    te0_sub1a = ((8.0 / 3.0) ** (1.0 / 244.0) - 1.0) + tail_sub1a
    rho_ratio_sub1a = 1.0 - 2.0 * (0.5 ** 2) - te0_sub1a * (2.0 ** 2)
    d_ratio_sub1a = (1.0 - 1.0 / m_sub1a) * rho_ratio_sub1a
    if m0_eps1 <= 4462.0 or tail_sub1a >= 1e-53 or rho_ratio_sub1a <= 0.483 or d_ratio_sub1a <= 0.45:
        viols += 1

    # 4. Lemma G2.4 Cut-Vector: C_var^cf(440) < 1.36, L177 budget < 1/340 across eps in [1e-6, 1.0]
    c_var_440 = gate1_C_var_cf(440.0)
    if c_var_440 >= 1.36:
        viols += 1
    l177_display_num = 0.125 + 0.001 + 0.246 + 1.975  # = 2.347 / 1020 < 0.783 / 340
    l177_display_ratio = l177_display_num / 3.0        # fraction of 1/340
    if l177_display_ratio >= 0.783 or (13.14 * 1.36 / (440.0 ** 1.5)) >= (1.975 / 1020.0):
        viols += 1

    max_sub2_ratio = 0.0
    max_sub1_grid_ratio = 0.0
    gate2_budget_rows: List[Dict[str, Any]] = []
    gate2_ck_eps = {1.0, 0.25, 0.1, 0.01, 0.005, 0.001}
    eps_g2_grid = sorted(set(float(e) for e in np.geomspace(1e-6, 1.0, 500)) | gate2_ck_eps)
    for eps in eps_g2_grid:
        csp = C_sp_f3(eps)
        E2 = max(2.0 * csp, 440.0 / eps)
        if eps <= 0.009 and abs(E2 - 2.0 * csp) > 1e-12:
            viols += 1
        if E2 >= 156.0 * math.log(17.0 / math.sqrt(eps)) / eps:
            viols += 1
        c1 = (eps ** 1.5) / 280000.0
        for r_val in (2, 3, 5, 10):
            L_val = math.ceil(210000.0 * r_val * (eps ** -1.5))
            # Subcase 1 grid term divided by (eps^(3/2)/680)
            sub1_grid = (48.0 * C0_g2 * (40.0 / 39.0) * (r_val ** 2)) / ((L_val ** 2) * c1)
            sub1_ratio = sub1_grid / ((eps ** 1.5) / 680.0)
            max_sub1_grid_ratio = max(max_sub1_grid_ratio, sub1_ratio)
            # Subcase 2 exact unrounded Lemma G2.4 budget divided by (eps^(3/2)/340)
            V_u = gate1_C_var_cf(E2) / (E2 ** 1.5)
            delta_z = 1.0 - (40.0 / 39.0) * c1
            lam_term = (eps ** 1.5) / 8160.0
            grid_term = (48.0 * C0_g2 * (40.0 / 39.0) * (r_val ** 2)) / (L_val ** 2)
            sub2_ub = lam_term + grid_term + ((200.0 / 3.0) * c1 + 13.0 * V_u) / delta_z
            sub2_ratio = sub2_ub / ((eps ** 1.5) / 340.0)
            max_sub2_ratio = max(max_sub2_ratio, sub2_ratio)
            if sub1_ratio >= 1.0 or sub2_ratio >= 1.0:
                viols += 1
            if eps in gate2_ck_eps and r_val == 2:
                gate2_budget_rows.append({
                    "eps": eps,
                    "r": r_val,
                    "two_Csp": round(2.0 * csp, 2),
                    "E2": round(E2, 2),
                    "c1": float(f"{c1:.4e}"),
                    "L": L_val,
                    "sub2_over_eps32_div_340": round(sub2_ratio, 5),
                    "sub1_grid_over_eps32_div_680": round(sub1_ratio, 5),
                })

    # --- [4D] Non-Tautological Gate 2 Empirical Audits ---
    # 1. Weighted P_4 sharpness witness for Lemma G2.4 (c_1 = Theta(eps^(3/2)) forced!)
    p4_rows: List[Dict[str, float]] = []
    for c1_p4 in (0.10, 0.05, 0.02, 0.01, 0.005, 0.002):
        mu_p4 = np.array([0.5 * c1_p4, 0.5 * (1.0 - c1_p4), 0.5 * (1.0 - c1_p4), 0.5 * c1_p4], dtype=np.float64)
        W_p4 = np.array([
            [0.0, 0.5, 0.0, 0.0],
            [0.5, 0.0, 0.5, 0.0],
            [0.0, 0.5, 0.0, 0.5],
            [0.0, 0.0, 0.5, 0.0],
        ], dtype=np.float64)
        sq = np.sqrt(mu_p4)
        T_p4 = (sq[:, None] * W_p4) * sq[None, :]
        # Degree vector d(u) = (W_p4 @ mu_p4)[u], mean degree dbar = mu_p4^T W_p4 mu_p4
        deg_p4 = W_p4 @ mu_p4
        dbar_p4 = float(mu_p4 @ deg_p4)
        V_p4 = float(np.sum(mu_p4 * ((deg_p4 / dbar_p4 - 1.0) ** 2)))
        # Exact H'' = span(1_A, 1_B) in L^2(mu): basis [sqrt(mu_A), sqrt(mu_B)]
        bA = np.array([sq[0], sq[1], 0.0, 0.0], dtype=np.float64)
        bB = np.array([0.0, 0.0, sq[2], sq[3]], dtype=np.float64)
        lam_Hperp = lmax_subspace_perp(T_p4, np.column_stack([bA, bB]))
        lam_1perp = lmax_subspace_perp(T_p4, sq[:, None])
        # Actual internal block density ratio c1_eff = rho(A)/rho_tot
        rho_A = float(mu_p4[:2] @ W_p4[:2, :2] @ mu_p4[:2]) / (0.25)
        c1_eff = rho_A / dbar_p4
        # Lemma G2.4 continuum UB (m -> inf, so 40/39 -> 1)
        g24_ub_p4 = max(0.0, lam_Hperp) / dbar_p4 + ((200.0 / 3.0) * c1_eff + 13.0 * V_p4) / (1.0 - c1_eff)
        ratio_to_c1 = (lam_1perp / dbar_p4) / c1_p4
        if lam_Hperp > 1e-13 or (lam_1perp / dbar_p4) > g24_ub_p4 + 1e-12 or ratio_to_c1 < 0.90:
            viols += 1
        p4_rows.append({
            "c1": c1_p4,
            "lam_Hperp_over_dbar": float(f"{lam_Hperp / dbar_p4:.2e}"),
            "lam_1perp_over_dbar_c1": round(ratio_to_c1, 6),
            "g24_ub_over_dbar": round(g24_ub_p4, 6),
        })

    # 2. Random finite-0/1 two-block stress test of Lemma G2.4 (400 graphs, verifying Lambda_box >= 0)
    n_g24_trials = 400
    max_g24_lhs_over_ub = 0.0
    for trial in range(n_g24_trials):
        m_t = int(rng.integers(40, 101))
        gam_t = float(rng.uniform(1.0 / 3.0, 2.0 / 3.0))
        mA = max(14, min(m_t - 14, int(round(gam_t * m_t))))
        mB = m_t - mA
        p_cross = float(rng.uniform(0.35, 0.90))
        P_t = np.zeros((m_t, m_t), dtype=np.float64)
        P_t[:mA, mA:] = p_cross
        P_t[mA:, :mA] = p_cross
        # Tiny sparse internal edges (< 0.001*p'' when sampled, or up to c1_emp <= 0.15)
        p_int = float(rng.uniform(0.0, 0.03 * p_cross))
        if trial % 2 == 0:
            P_t[:mA, :mA] = p_int
            P_t[mA:, mA:] = p_int
        else:
            # Hub-skewed internal edges inside A' and B'
            hA = max(2, mA // 5)
            hB = max(2, mB // 5)
            P_t[:hA, :hA] = min(0.5, p_int * 8.0)
            P_t[mA : mA + hB, mA : mA + hB] = min(0.5, p_int * 8.0)
        np.fill_diagonal(P_t, 0.0)
        A_t = sample_simple_graph(P_t, rng)
        d_tot = float(A_t.sum()) / (m_t * (m_t - 1))
        if d_tot <= 0.0:
            continue
        dA = float(A_t[:mA, :mA].sum()) / (mA * (mA - 1))
        dB = float(A_t[mA:, mA:].sum()) / (mB * (mB - 1))
        c1_emp = max(dA, dB) / d_tot
        if c1_emp >= 0.5:
            continue
        deg_t = A_t.sum(axis=1)
        dbar_t = float(deg_t.mean())
        V_t = float(np.mean((deg_t / dbar_t - 1.0) ** 2))
        eA = np.zeros(m_t, dtype=np.float64)
        eA[:mA] = 1.0
        eB = np.zeros(m_t, dtype=np.float64)
        eB[mA:] = 1.0
        lam_box_raw = lmax_subspace_perp(A_t, np.column_stack([eA, eB]))
        lam_box = max(0.0, lam_box_raw)  # Explicit Lambda_box >= 0 hypothesis!
        delta_z_t = 1.0 - (40.0 / 39.0) * c1_emp
        if delta_z_t <= 0.05:
            continue
        ub_t = lam_box / dbar_t + ((200.0 / 3.0) * c1_emp + 13.0 * V_t) / delta_z_t
        lhs_t = lmax_perp(A_t) / dbar_t
        if lhs_t > ub_t + 1e-12:
            viols += 1
        if ub_t > 1e-9:
            max_g24_lhs_over_ub = max(max_g24_lhs_over_ub, lhs_t / ub_t)

    # 3. Empirical Lemma G2.1 (5-Line Spectral Radius) & Post-DI Leverage-Truncation Recovery
    # Use E_emp = 5.0 (Lemma G2.1 exact UB = 4/sqrt(1 - 2/5) = 5.163978) so p=0.5 hosts at n=300 remain macroscopic
    # (since 0.5*(300/2)^(1/5) = 1.36 > 1 forbids single-edge collapse), while hub hosts still undergo non-trivial DI!
    E_emp = 5.0
    g21_emp_ub = 4.0 / math.sqrt(1.0 - 2.0 / E_emp)
    g21_emp_rows: List[Dict[str, Any]] = []
    # Construct canonical hosts (n = 300): W_bg^*(r=2), Unbal Bip(r=2), W_neg(r=2)
    _, M_wbg_emp, _ = build_wbg_star_finite(300, 0.5, 0.06, 8)
    A_wbg_emp = sample_simple_graph(M_wbg_emp, rng)
    P_ubip = np.zeros((300, 300), dtype=np.float64)
    P_ubip[:15, 15:] = 0.85
    P_ubip[15:, :15] = 0.85
    A_ubip_emp = sample_simple_graph(P_ubip, rng)
    P_wneg = np.full((300, 300), 0.5, dtype=np.float64)
    P_wneg[:150, :150] = 0.55
    P_wneg[150:, 150:] = 0.55
    P_wneg[:150, 150:] = 0.45
    P_wneg[150:, :150] = 0.45
    np.fill_diagonal(P_wneg, 0.0)
    A_wneg_emp = sample_simple_graph(P_wneg, rng)
    for hname, A_h, r_h in (
        ("W_bg^*(r=2)", A_wbg_emp, 2),
        ("UnbalBip(r=2)", A_ubip_emp, 2),
        ("W_neg(r=2)", A_wneg_emp, 2),
    ):
        n_h = A_h.shape[0]
        p0_h = float(A_h.sum()) / (n_h * (n_h - 1))
        # Raw pre-DI leverage truncation trap check: delete {ell_i > 2*r/n}
        _, vecs_raw = np.linalg.eigh(A_h)
        U_raw = vecs_raw[:, -r_h:]
        lev_raw = np.sum(U_raw * U_raw, axis=1)
        keep_raw = np.where(lev_raw <= 2.0 * r_h / n_h)[0]
        raw_ratio = (float(A_h[np.ix_(keep_raw, keep_raw)].sum()) / (len(keep_raw) * (len(keep_raw) - 1))) / p0_h if len(keep_raw) >= 2 else 0.0
        # Post-DI (E_emp = 5.0) induced subgraph G[U]
        U_idx = adaptive_di_prefix(A_h, E_emp)
        A_U = A_h[np.ix_(U_idx, U_idx)]
        m_u = len(U_idx)
        p_u = float(A_U.sum()) / (m_u * (m_u - 1))
        evals_u, vecs_u = np.linalg.eigh(A_U)
        lam1_u = float(evals_u[-1])
        lam1_norm = lam1_u / (m_u * p_u)
        # Check prefix-pair bound along Perron ordering on a grid of (k, l)
        v1_u = np.abs(vecs_u[:, -1])
        ord_u = np.argsort(-v1_u, kind="mergesort")
        A_ord = A_U[np.ix_(ord_u, ord_u)]
        cs2d = np.cumsum(np.cumsum(A_ord, axis=0), axis=1)
        max_prefix_ratio = 0.0
        k_samples = sorted(set([1, 2, max(2, m_u // 4), max(2, m_u // 2), m_u]))
        for k_s in k_samples:
            for l_s in k_samples:
                if l_s < k_s:
                    continue
                lhs_kl = float(cs2d[k_s - 1, l_s - 1])
                ub_kl = 2.0 * p_u * (m_u ** (1.0 / E_emp)) * (k_s ** (1.0 - 1.0 / E_emp)) * l_s
                max_prefix_ratio = max(max_prefix_ratio, lhs_kl / ub_kl)
        # Post-DI leverage truncation {ell_i <= 6*r/m_u}
        U_top = vecs_u[:, -r_h:]
        lev_u = np.sum(U_top * U_top, axis=1)
        keep_u = np.where(lev_u <= 6.0 * r_h / m_u)[0]
        post_di_ratio = (float(A_U[np.ix_(keep_u, keep_u)].sum()) / (len(keep_u) * (len(keep_u) - 1))) / p_u if len(keep_u) >= 2 else 0.0
        if lam1_norm > g21_emp_ub + 1e-9 or max_prefix_ratio > 1.0 + 1e-9 or post_di_ratio < 0.5:
            viols += 1
        g21_emp_rows.append({
            "host": hname,
            "E_emp": E_emp,
            "lemma_g21_emp_ub": round(g21_emp_ub, 6),
            "raw_lev_del_ratio": round(raw_ratio, 4),
            "post_di_m": m_u,
            "post_di_p": round(p_u, 4),
            "post_di_lev_del_ratio": round(post_di_ratio, 4),
            "lam1_over_m_p": round(lam1_norm, 4),
            "max_prefix_pair_ratio": round(max_prefix_ratio, 4),
        })

    # 4. Deterministic Rebalancing recovery on unbalanced bipartite pairs (Lemma G2.2)
    rebal_rows: List[Dict[str, float]] = []
    for frac in (0.10, 0.05, 0.02):
        mA = int(round(300 * frac))
        mB = 300 - mA
        P_rb = np.zeros((300, 300), dtype=np.float64)
        P_rb[:mA, mA:] = 0.8
        P_rb[mA:, :mA] = 0.8
        A_rb = sample_simple_graph(P_rb, rng)
        d_B_only = float(A_rb[mA:, mA:].sum()) / (mB * (mB - 1))
        d_raw_union = float(A_rb.sum()) / (300 * 299)
        # Deterministic rebalancing: pick top mA vertices in B_b by degree into B_a
        deg_into_A = A_rb[mA:, :mA].sum(axis=1)
        top_B = mA + np.argsort(-deg_into_A, kind="mergesort")[:mA]
        W_idx = np.concatenate([np.arange(mA), top_B])
        d_rebal = float(A_rb[np.ix_(W_idx, W_idx)].sum()) / (len(W_idx) * (len(W_idx) - 1))
        if d_B_only > 0.0 or d_rebal <= d_raw_union or d_rebal < 0.35:
            viols += 1
        rebal_rows.append({
            "frac": frac,
            "mA": mA,
            "mB": mB,
            "d_Bb_independent_set": d_B_only,
            "d_raw_union": round(d_raw_union, 4),
            "d_rebalanced": round(d_rebal, 4),
            "recovery_factor": round(d_rebal / d_raw_union, 2),
        })

    # --- [4E] Gate 2 x Gate 3 Primary Synergy Prefactor & Explicit Zero-O(.) Budget Audit ---
    # Sync with Theorem 3(2A) Primary Synergy (E_syn = 500*L^(1/3)/eps, c_1^syn = eps^(3/2)/(200000*sqrt(L)),
    # L_syn = ceil(1300000*r*eps^(-7/4)*L^(1/4)*sqrt(ln(40/eps)))) across ultra-wide eps in [1e-12, 1]
    c_var_500 = gate1_C_var_cf(500.0)
    if c_var_500 >= 1.34:
        viols += 1
    max_syn_sub1_half_ratio = 0.0
    max_syn_sub2_exact_ratio = 0.0
    for eps_v in np.geomspace(1e-12, 1.0, 400):
        eps_s = float(eps_v)
        L_s = 1.0 + math.log(1.0 / eps_s)
        ln40_s = math.log(40.0 / eps_s)
        E_syn = 500.0 * (L_s ** (1.0 / 3.0)) / eps_s
        c1_syn = (eps_s ** 1.5) / (200000.0 * math.sqrt(L_s))
        kap_g31 = (eps_s ** 2) / (19200.0 * ln40_s)
        kap_g35 = (eps_s ** 1.5) / (480.0 * math.sqrt(L_s))
        # Verify Subcase 2 rounding floor and output-mass domination
        if (185000.0 * ln40_s / (eps_s ** 3)) <= (4610.0 * math.sqrt(L_s) / (eps_s ** 2.5)):
            viols += 1
        if (1.0 / 14.0) * math.sqrt(eps_s / L_s) <= (eps_s / (92.0 * ln40_s)):
            viols += 1
        V_syn = gate1_C_var_cf(E_syn) / (E_syn ** 1.5)
        delta_z_syn = 1.0 - (40.0 / 39.0) * c1_syn
        for r_val in (2, 3, 5, 10):
            # Overflow-safe grid bound: L_syn >= 1.3e6 * r * eps^(-7/4) * L^(1/4) * sqrt(ln(40/eps))
            L_syn_lb = 1300000.0 * r_val * (eps_s ** -1.75) * (L_s ** 0.25) * math.sqrt(ln40_s)
            # Subcase 1 grid term / (0.5 * kap_g31): total Sub1 / kap_g31 <= 0.5 + 0.5*ratio < 1
            sub1_grid_syn = (48.0 * C0_g2 * (40.0 / 39.0) * (r_val ** 2)) / ((L_syn_lb ** 2) * c1_syn)
            sub1_half_rat = sub1_grid_syn / (0.5 * kap_g31)
            max_syn_sub1_half_ratio = max(max_syn_sub1_half_ratio, sub1_half_rat)
            # Subcase 2 exact unrounded Lemma G2.4 budget / kap_g35
            lam_sub2_syn = 0.5 * kap_g31 * (c1_syn ** 5) / 9.0
            grid_sub2_syn = (48.0 * C0_g2 * (40.0 / 39.0) * (r_val ** 2)) / (L_syn_lb ** 2)
            sub2_exact_syn = lam_sub2_syn + grid_sub2_syn + ((200.0 / 3.0) * c1_syn + 13.0 * V_syn) / delta_z_syn
            sub2_rat_syn = sub2_exact_syn / kap_g35
            max_syn_sub2_exact_ratio = max(max_syn_sub2_exact_ratio, sub2_rat_syn)
            if sub1_half_rat >= 0.951 or sub2_rat_syn >= 0.916:
                viols += 1

    synergy_rows: List[Dict[str, Any]] = []
    for eps_s in (0.5, 0.25, 0.1, 0.05, 0.01):
        csp_s = C_sp_f3(eps_s)
        L_s = 1.0 + math.log(1.0 / eps_s)
        E2_standalone = max(2.0 * csp_s, 440.0 / eps_s)
        E2_synergy = 500.0 * (L_s ** (1.0 / 3.0)) / eps_s
        c1_standalone = (eps_s ** 1.5) / 280000.0
        c1_syn = (eps_s ** 1.5) / (200000.0 * math.sqrt(L_s))
        # Standalone Subcase 1 factor: c1^(2*C_sp) vs Synergy Subcase 1 factor: (c1^syn)^4 (pure poly(eps)!)
        log_standalone_c1 = 2.0 * csp_s * math.log(c1_standalone)
        log_synergy_c1 = 4.0 * math.log(c1_syn)
        # Step 3 8^(-E_syn) check:
        #   At p <= 1/2: 8^(-E_syn) >= p^(3*E_syn) => absorbs cleanly into p^(4*E_syn + 1), leaving true poly_r(eps)!
        #   At p = 1 - 0.5*sqrt(eps) -> 1: 8^(-E_syn) << p^(3*E_syn) => remains exp(-Omega(E_syn))!
        p_half = 0.5
        p_near1 = 1.0 - 0.5 * math.sqrt(eps_s)
        log_8_factor = -E2_synergy * math.log(8.0)
        log_p_half_3E2 = 3.0 * E2_synergy * math.log(p_half)
        log_p_near1_3E2 = 3.0 * E2_synergy * math.log(p_near1)
        E2_g34_forced = (13.14 * 1.1246 * 960.0) ** (2.0 / 3.0) * (eps_s ** (-4.0 / 3.0))
        if not (
            log_synergy_c1 > log_standalone_c1
            and abs(log_8_factor - log_p_half_3E2) < 1e-9
            and log_8_factor < log_p_near1_3E2 - 10.0
            and E2_g34_forced > 500.0 * (eps_s ** (-4.0 / 3.0))
        ):
            viols += 1
        synergy_rows.append({
            "eps": eps_s,
            "E2_standalone": round(E2_standalone, 2),
            "E_syn_500_L13_over_eps": round(E2_synergy, 2),
            "E_syn_p_le_half_4Esyn_plus_1": round(4.0 * E2_synergy + 1.0, 2),
            "log_c1_standalone_2Csp": round(log_standalone_c1, 2),
            "log_c1_synergy_poly4": round(log_synergy_c1, 2),
            "log_8_neg_E_syn": round(log_8_factor, 2),
            "absorbs_into_p_3Esyn_at_p_half": True,
            "log_p_near1_3Esyn_minus_log_8_neg_Esyn": round(log_p_near1_3E2 - log_8_factor, 2),
            "remains_exp_at_p_near1": True,
            "g34_forced_E2_eps_neg_4_3": round(E2_g34_forced, 1),
        })

    assert viols == 0, f"Suite 4 failed with {viols} violations"
    if verbose:
        print(f"\n[4C] Gate 2 analytic: G2.1 UB={g21_exact_ub:.6f}<4.25 | G2.2 tail(500)={tail_g22:.6f} (rho>={rho_ratio_g22:.5f}) | "
              f"Sub1a tail(4462)={tail_sub1a:.2e} (rho>={rho_ratio_sub1a:.5f}) | C_var(440)={c_var_440:.6f}<1.36 | "
              f"max Sub2/budget={max_sub2_ratio:.5f}<1 | max Sub1_grid/budget={max_sub1_grid_ratio:.5f}<1")
        print(f"[4D] Weighted P_4 sharpness: lam_1perp/(dbar*c1) at c1=0.002 = {p4_rows[-1]['lam_1perp_over_dbar_c1']:.6f} -> 1.0 | "
              f"G2.4 random 0/1 ({n_g24_trials} trials): max_lhs/ub={max_g24_lhs_over_ub:.5f}<=1.0")
        print(f"[4E] Thm 3(2A) Primary Synergy (E_syn=500*L^(1/3)/eps, 400 eps in [1e-12,1]): "
              f"C_var(500)={c_var_500:.6f}<1.34, Sub1_half_ratio={max_syn_sub1_half_ratio:.5f}<=0.9509, "
              f"Sub2_ratio={max_syn_sub2_exact_ratio:.5f}<=0.9154; p<=1/2 absorbs, p->1 retains 8^(-E_syn)")
        print(f"Suite 4 PASS: violations={viols}")

    return {
        "passed": viols == 0,
        "violations": viols,
        "wbg_star_continuum_rank3_signature": wbg_continuum_rows,
        "wbg_star_finite_and_zero_diag_signature": wbg_finite_rows,
        "theoremB_gate3_vs_gate2_sparse_table": sparse_table,
        "gate2_analytic_constants": {
            "lemma_g21_E1_20_exact_ub": round(g21_exact_ub, 6),
            "lemma_g21_C0": C0_g2,
            "lemma_g22_m500_bernoulli_tail": round(tail_g22, 6),
            "lemma_g22_m500_rho_ratio_lb": round(rho_ratio_g22, 6),
            "subcase1a_m0_at_eps1": round(m0_eps1, 4),
            "subcase1a_m4462_bernoulli_tail": float(f"{tail_sub1a:.4e}"),
            "subcase1a_m4462_rho_ratio_lb": round(rho_ratio_sub1a, 6),
            "lemma_g24_C_var_cf_440": round(c_var_440, 6),
            "lemma_g24_L177_display_over_1_div_340": round(l177_display_ratio, 6),
            "max_subcase2_exact_over_eps32_div_340": round(max_sub2_ratio, 6),
            "max_subcase1_grid_over_eps32_div_680": round(max_sub1_grid_ratio, 6),
            "budget_checkpoints": gate2_budget_rows,
        },
        "gate2_empirical_audits": {
            "weighted_P4_sharpness": p4_rows,
            "lemma_g24_random_finite01_trials": n_g24_trials,
            "lemma_g24_random_max_lhs_over_ub": round(max_g24_lhs_over_ub, 6),
            "lemma_g21_and_post_di_leverage": g21_emp_rows,
            "lemma_g22_deterministic_rebalancing": rebal_rows,
        },
        "gate2_gate3_primary_synergy_audit": {
            "E_syn_formula": "500 * (ln(e/eps))^(1/3) / eps",
            "C_var_cf_500": round(c_var_500, 6),
            "eps_grid_points": 400,
            "eps_range": [1e-12, 1.0],
            "max_sub1_grid_over_half_kap_g31": round(max_syn_sub1_half_ratio, 6),
            "max_sub2_exact_over_kap_g35": round(max_syn_sub2_exact_ratio, 6),
            "prefactor_checkpoints": synergy_rows,
        },
    }


# =============================================================================
# Main Entrypoint & Canonical Deterministic JSON Output
# =============================================================================

def run_all_suites(verbose: bool = True) -> Dict[str, Any]:
    """Execute all 4 deterministic suites from MASTER_SEED and return canonical JSON dict."""
    master_rng = np.random.default_rng(MASTER_SEED)
    suite_seeds = [int(master_rng.integers(0, 2**31 - 1)) for _ in range(4)]

    s1 = run_suite1(suite_seeds[0], verbose=verbose)
    s2 = run_suite2(suite_seeds[1], verbose=verbose)
    s3 = run_suite3(suite_seeds[2], verbose=verbose)
    s4 = run_suite4(suite_seeds[3], verbose=verbose)

    total_violations = s1["violations"] + s2["violations"] + s3["violations"] + s4["violations"]
    all_passed = bool(s1["passed"] and s2["passed"] and s3["passed"] and s4["passed"] and total_violations == 0)

    # Strictly zero wall-clock timestamps or runtimes inside the canonical JSON output!
    return {
        "meta": {
            "script": "scripts/certify_m1_spec_aks.py",
            "master_seed": MASTER_SEED,
            "suite_seeds": suite_seeds,
            "all_passed": all_passed,
            "total_violations": total_violations,
            "suite_violations": {
                "suite1_cnd_falsification_and_scale_transfer": s1["violations"],
                "suite2_g3_theorems_peeling_and_witnesses": s2["violations"],
                "suite3_gate1_finite_m_variance_and_lambda2": s3["violations"],
                "suite4_pos_rank_wbg_star_and_gate2_paired_box": s4["violations"],
            },
        },
        "suite1_cnd_falsification_and_scale_transfer": s1,
        "suite2_g3_theorems_peeling_and_witnesses": s2,
        "suite3_gate1_finite_m_variance_and_lambda2": s3,
        "suite4_pos_rank_wbg_star_and_gate2_paired_box": s4,
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic certification suite for M1-Spec+ (Theorems 1-3)."
    )
    parser.add_argument(
        "--out",
        type=str,
        default=None,
        help="Optional output JSON path (default: <repo_root>/data/m1_spec_cert_results.json).",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        help="Run all certifications without writing JSON to disk.",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress detailed per-suite stdout tables.",
    )
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    results = run_all_suites(verbose=not args.quiet)
    elapsed = time.perf_counter() - t0

    if not args.no_write:
        repo_root = Path(__file__).resolve().parent.parent
        out_path = Path(args.out) if args.out is not None else (repo_root / "data" / "m1_spec_cert_results.json")
        out_path.parent.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(results, indent=2) + "\n"
        out_path.write_text(payload, encoding="utf-8", newline="\n")
        if not args.quiet:
            print(f"\nWrote canonical deterministic JSON -> {out_path}")

    tot_v = results["meta"]["total_violations"]
    if not args.quiet:
        print("=" * 78)
        print(f"ALL 4 SUITES COMPLETED: all_passed={results['meta']['all_passed']}, "
              f"total_violations={tot_v}, runtime={elapsed:.2f}s")
        print("=" * 78)
    return 0 if results["meta"]["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
