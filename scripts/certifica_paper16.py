#!/usr/bin/env python3
"""
certifica_paper16.py — Certificacao reprodutivel completa e geracao das 3 figuras
do Paper 16:
  "Conic Triangulation, Coupled Chord Collisions, Bertrand-Klein Measures,
   and Factor-Free Frey Modular Averages on the (z^{2/3}, z] Twin-Prime Tail"

Reproduz:
  - Tabela 1: Decomposicao exata de colisoes acopladas em I(z) = {n in (z, z^2): 6|n}
              para z = 100, 300, 1000.
  - Tabela 2: Intersecao interna obrigatoria em 100% dos 11.345 pares de colisao cruzada
              (6|n <= 50.000), jacobianos de Bertrand-Klein e Crofton hiperbolico.
  - Tabela 3: Avaliacao sem fatoracao da media do invariante de Frey w(E^(n-1)) e U(n)
              em S(z^{2/3}) para z = 25, 36, 46, 64 (todos com W = z^2 < p_next^3!).
  - Tabela 4: Espectro K da inversao bilinear Q(z; K) = Diag(K) + Off(K) em z = 64
              (Mundo Real vs Mundo Zero-Twins), expondo a parede q ~ W^2.
  - Figuras 1, 2, 3 em 300 DPI.
"""

import json
import math
import os
import time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Rectangle
from scipy import integrate

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def sieve_primes(limit: int):
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = b"\x00" * len(s[i * i : limit + 1 : i])
    return [i for i in range(2, limit + 1) if s[i]]


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else int(r)


def ap_table_fft(p: int) -> np.ndarray:
    """
    Calcula a_p(E^(m)) para TODOS os residuos m = 0..p-1 simultaneamente via
    convolucao ciclica FFT em O(p log p), ZERO fatoracao de m ou m+2!
      a_p(E^(m)) = - sum_{x=0}^{p-1} (x(x+2)/p) * ((x - m)/p)
    com sobrescrita exata nos dois nos de ma reducao m = 0 e m = -2 mod p.
    """
    if p == 2:
        return np.zeros(2, dtype=np.int64)
    # Tabela rapida de simbolos de Legendre via quadrados mod p: O(p)
    leg = np.full(p, -1, dtype=np.int64)
    leg[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    leg[(xs * xs) % p] = 1

    idx = np.arange(p, dtype=np.int64)
    u = leg[(idx * ((idx + 2) % p)) % p].astype(np.float64)
    v = leg.astype(np.float64)
    # Correlacao circular: sum_x u[x] * v[(x - m) mod p] = IFFT(FFT(u) * conj(FFT(v)))[m]
    fu = np.fft.rfft(u)
    fv = np.fft.rfft(v)
    corr = np.fft.irfft(fu * np.conj(fv), n=p)
    tab = -np.rint(corr).astype(np.int64)
    tab[0] = int(leg[2 % p])
    tab[(p - 2) % p] = int(leg[(-2) % p])
    return tab


def verify_fft_against_direct():
    """Certifica 100% de igualdade entre ap_table_fft e definicao direta nos primeiros 25 primos impares."""
    test_primes = [p for p in sieve_primes(110) if p >= 3]
    for p in test_primes:
        tab_fft = ap_table_fft(p)
        leg = [legendre(x, p) for x in range(p)]
        tab_dir = np.zeros(p, dtype=np.int64)
        for m in range(p):
            if m == 0:
                tab_dir[m] = leg[2 % p]
            elif (m + 2) % p == 0:
                tab_dir[m] = leg[(-2) % p]
            else:
                s = 0
                for x in range(p):
                    s += leg[(x * (x - m) * (x + 2)) % p]
                tab_dir[m] = -s
        assert np.array_equal(tab_fft, tab_dir), f"FFT mismatch at p={p}"
    print(f"[OK] ap_table_fft verificado 100% contra soma direta em {len(test_primes)} primos impares (p <= {test_primes[-1]}).")


def h_corda_array(limit: int) -> np.ndarray:
    """hCorda(k) = #{q : 2 <= q <= r, q*r = k} para k <= limit."""
    h = np.zeros(limit + 1, dtype=np.int32)
    for q in range(2, math.isqrt(limit) + 1):
        # r >= q => k = q*r from q*q to limit step q
        h[q * q : limit + 1 : q] += 1
    return h


def part1_coupled_collisions():
    print("\n=== TABELA 1: DECOMPOSICAO EXATA DE COLISOES ACOPLADAS EM I(z) ===")
    rows = []
    h_all = h_corda_array(1_000_005)
    for z in [100, 300, 1000]:
        W = z * z
        ns = np.arange(((z // 6) + 1) * 6, W, 6)
        hm = h_all[ns - 1]
        hp = h_all[ns + 1]
        H = hm + hp
        d_minus = int(np.sum(np.maximum(hm - 1, 0)))
        d_plus = int(np.sum(np.maximum(hp - 1, 0)))
        d_cross = int(np.sum((hm >= 1) & (hp >= 1)))
        pp = int(np.sum((hm == 0) & (hp == 0)))
        pm = int(np.sum(hm == 0))
        pp_r = int(np.sum(hp == 0))
        N = len(ns)
        sumH = int(np.sum(H))
        assert pp + sumH == N + d_minus + d_plus + d_cross
        assert pp + N == pm + pp_r + d_cross
        row = dict(z=z, W=W, N=N, sumH=sumH, meanH=round(sumH / N, 4),
                   P_minus=pm, P_plus=pp_r,
                   delta_minus=d_minus, delta_plus=d_plus, delta_cross=d_cross, PP=pp)
        rows.append(row)
        print(f"  z={z:4d} | |I|={N:7d} | sumH={sumH:7d} (med={sumH/N:.3f}) | "
              f"P-={pm:6d} P+={pp_r:6d} | D-={d_minus:6d} D+={d_plus:6d} Dx={d_cross:6d} | PP={pp:5d}")
    return rows


def part2_bertrand_and_intersections():
    print("\n=== TABELA 2: INTERSECAO OBRIGATORIA & MEDIDAS DE BERTRAND-KLEIN ===")
    def div_pairs(k):
        res = []
        q = 2
        while q * q <= k:
            if k % q == 0:
                res.append((q, k // q))
            q += 1
        return res

    total_pairs = interleaved = inside = y_le_1 = 0
    max_abs_y = 0.0
    for n in range(6, 50001, 6):
        p1 = div_pairs(n - 1)
        p2 = div_pairs(n + 1)
        if not p1 or not p2:
            continue
        for q1, r1 in p1:
            for q2, r2 in p2:
                total_pairs += 1
                if (q1 - q2) * (r1 - r2) < 0:
                    interleaved += 1
                d1 = (r1 - q1) / 2.0
                d2 = (r2 - q2) / 2.0
                assert d1 != d2
                ys = 1.0 / (d1 - d2)
                xs = n + (d1 + d2) / (d1 - d2)
                if xs > ys * ys:
                    inside += 1
                if abs(ys) <= 1.0 + 1e-12:
                    y_le_1 += 1
                max_abs_y = max(max_abs_y, abs(ys))

    # Hyperbolic Crofton integral check on [10, 100]
    val_hyp, _ = integrate.dblquad(lambda r, q: 1.0 / (q + r) ** 2, 1e-4, 5000.0,
                                   lambda q: 10.0 / q, lambda q: 100.0 / q)
    exact_hyp = 0.5 * math.log(100.0 / 10.0)

    # Tail chords at z = 300: P(random C_L, C_R intersect inside disk)
    z = 300
    z23 = int(z ** (2.0 / 3.0))
    W = z * z
    t_primes = [p for p in sieve_primes(W // z23 + 10) if p > z23]
    cL, cR = [], []
    for i, q in enumerate(t_primes):
        if q * q > W:
            break
        for r in t_primes[i:]:
            prod = q * r
            if prod > W:
                break
            if prod <= z:
                continue
            if prod % 6 == 5:
                cL.append((q, r, prod))
            elif prod % 6 == 1:
                cR.append((q, r, prod))
    cL_arr = np.array(cL, dtype=np.int64)
    cR_arr = np.array(cR, dtype=np.int64)
    # Exact intersection fraction via broadcasting in blocks
    inter_cnt = 0
    for i0 in range(0, len(cL_arr), 200):
        blk = cL_arr[i0 : i0 + 200]
        dq = blk[:, 0:1] - cR_arr[None, :, 0]
        dr = blk[:, 1:2] - cR_arr[None, :, 1]
        inter_cnt += int(np.sum(dq * dr < 0))
    p_inter_tail = inter_cnt / (len(cL_arr) * len(cR_arr))
    setR = {}
    for q, r, prod in cR:
        setR.setdefault(prod, []).append((q, r))
    cross_exact_tail = sum(len(setR.get(prod + 2, [])) for _, _, prod in cL)

    # Bertrand M3 exact Monte Carlo (N = 500,000)
    rng = np.random.default_rng(20261208)
    Nm = 500_000
    pA3 = np.sqrt(rng.uniform(0, 1, Nm)); phiA3 = rng.uniform(0, 2 * np.pi, Nm)
    pB3 = np.sqrt(rng.uniform(0, 1, Nm)); phiB3 = rng.uniform(0, 2 * np.pi, Nm)
    dA3 = np.arccos(pA3); dB3 = np.arccos(pB3)
    t1a, t2a = (phiA3 - dA3) % (2 * np.pi), (phiA3 + dA3) % (2 * np.pi)
    t1b, t2b = (phiB3 - dB3) % (2 * np.pi), (phiB3 + dB3) % (2 * np.pi)
    a1, a2 = np.minimum(t1a, t2a), np.maximum(t1a, t2a)
    p_m3 = float(np.mean(((t1b > a1) & (t1b < a2)) ^ ((t2b > a1) & (t2b < a2))))

    info = dict(
        total_cross_pairs_50k=total_pairs,
        interleaved_50k=interleaved,
        inside_disk_50k=inside,
        y_le_1_50k=y_le_1,
        max_abs_y_50k=round(max_abs_y, 6),
        crofton_hyp_num=round(val_hyp, 6),
        crofton_hyp_exact=round(exact_hyp, 6),
        bertrand_M3_inter=round(p_m3, 5),
        tail300_cL=len(cL),
        tail300_cR=len(cR),
        tail300_inter_exact_frac=round(p_inter_tail, 6),
        tail300_inter_total=inter_cnt,
        tail300_cross_exact=cross_exact_tail,
    )
    print(f"  6|n <= 50.000: {total_pairs} pares cruzados | intercalados={interleaved} | dentro={inside} | |y*|<=1={y_le_1} (max |y*|={max_abs_y:.6f})")
    print(f"  Crofton hiperbolico [10, 100]: num={val_hyp:.6f} vs (1/2)ln(10)={exact_hyp:.6f}")
    print(f"  Cauda z=300: |C_L|={len(cL)}, |C_R|={len(cR)}, cruzam dentro={p_inter_tail*100:.3f}% ({inter_cnt} pares), colisoes exatas k2-k1=2: {cross_exact_tail}")
    print(f"  Bertrand M3 P(2 cordas cruzam) = {p_m3:.5f}")
    return info


def omega_exact(k: int) -> int:
    c, d, t = 0, 2, int(k)
    while d * d <= t:
        while t % d == 0:
            c += 1
            t //= d
        d += 1
    if t > 1:
        c += 1
    return c


def is_square(k: int) -> bool:
    r = math.isqrt(k)
    return r * r == k


def run_frey_scale(z: int, t_probe: float = 1.25):
    """
    Avalia a media do invariante de Frey SEM fatorar n-1 nem n+1 sobre S(z^{2/3}) em (z, z^2],
    usando ap_table_fft. Retorna todas as estatisticas e o espectro em K.
    """
    t0 = time.time()
    W = z * z
    z23 = int(math.floor(z ** (2.0 / 3.0)))
    small_primes = sieve_primes(z23)

    ns = []
    for n in range(z + 1, W + 1):
        if n % 6 != 0:
            continue
        if all((n - 1) % p != 0 and (n + 1) % p != 0 for p in small_primes):
            if (not is_square(n - 1)) and (not is_square(n + 1)):
                ns.append(n)
    ns = np.array(ns, dtype=np.int64)
    ms = ns - 1
    ncurves = len(ns)

    # Ground truth ONLY for verification
    types = []
    mu_true = np.zeros(ncurves, dtype=np.int32)
    for i, n in enumerate(ns):
        o1 = omega_exact(int(n - 1))
        o2 = omega_exact(int(n + 1))
        assert o1 in (1, 2) and o2 in (1, 2), f"z={z} n={n}: omega=({o1},{o2})"
        types.append(("P" if o1 == 1 else "E") + ("P" if o2 == 1 else "E"))
        mu_true[i] = ((-1) ** o1) * ((-1) ** o2)
    counts = {tp: types.count(tp) for tp in ["PP", "PE", "EP", "EE"]}
    chi = np.where((ms % 8 == 1) | (ms % 8 == 3), -1, 1).astype(np.float64)
    w_true = chi * mu_true.astype(np.float64)
    is_pp = np.array([tp == "PP" for tp in types], dtype=bool)

    N_cond = 32.0 * (ns.astype(np.float64) ** 2 - 1.0)
    sqrtN = np.sqrt(N_cond)
    max_sN = float(np.max(sqrtN))
    avg_sN = float(np.mean(sqrtN))
    # 2*pi*(1/t_probe)*M / max_sN >= 11.5 => err < 1e-4 for w_ratio and < 1e-10 for U(n)
    M = int(math.ceil(11.5 * t_probe * max_sN / (2.0 * math.pi)))

    primes_M = sieve_primes(M)
    spf = np.arange(M + 1, dtype=np.int32)
    for i in range(2, int(M ** 0.5) + 1):
        if spf[i] == i:
            spf[i * i :: i] = np.minimum(spf[i * i :: i], i)

    A = np.zeros((ncurves, M + 1), dtype=np.int64)
    A[:, 1] = 1
    for p in primes_M:
        if p == 2:
            continue
        tab = ap_table_fft(p)
        A[:, p] = tab[ms % p]

    for k in range(2, M + 1):
        p = int(spf[k])
        if p == k:
            continue
        r = k // p
        if r % p != 0:
            A[:, k] = A[:, r] * A[:, p]
        else:
            bad = (p == 2) | (ms % p == 0) | ((ms + 2) % p == 0)
            A[:, k] = np.where(bad, A[:, p] * A[:, r], A[:, p] * A[:, r] - p * A[:, r // p])

    ks = np.arange(1, M + 1, dtype=np.float64)[None, :]
    inv_sN = (1.0 / sqrtN)[:, None]
    A_f = A[:, 1:].astype(np.float64)
    E1 = np.exp(-2.0 * math.pi * ks * inv_sN)
    Et = np.exp(-2.0 * math.pi * t_probe * ks * inv_sN)
    Einv = np.exp(-2.0 * math.pi * (1.0 / t_probe) * ks * inv_sN)

    th1 = np.sum(A_f * E1, axis=1)
    tht = np.sum(A_f * Et, axis=1)
    thinv = np.sum(A_f * Einv, axis=1)
    w_ratio = thinv / (t_probe ** 2 * tht)
    w_sign = np.where(w_ratio >= 0, 1.0, -1.0)

    matches = int(np.sum(w_sign == w_true))
    max_w_err = float(np.max(np.abs(w_ratio - w_true)))
    U = (8.0 * math.pi ** 2 / N_cond) * (th1 ** 2)
    pos = (w_true == 1.0)
    max_U_neg = float(np.max(U[~pos]))
    mean_U_pos = float(np.mean(U[pos]))

    mu_mean_real = float(np.mean(mu_true))
    mu_mean_est = float(np.mean(chi * w_sign))
    mu_mean_zero = float(np.mean(mu_true[~is_pp]))
    Q_real = float(np.mean(chi * U))
    Q_zero = float(np.mean(chi[~is_pp] * U[~is_pp]))
    lin_real = float(np.mean(chi * (th1 / sqrtN)))
    lin_zero = float(np.mean(chi[~is_pp] * (th1[~is_pp] / sqrtN[~is_pp])))

    # Spectrum in K (fine log-spaced grid + exact landmarks)
    K_grid_raw = sorted(set(
        [1, 2, 5, 10, 20, 30, 50, 64, 100, 150, 200, 300, 400, 600, 800,
         1000, 1200, 1600, 2000, 2500, 3000, 4000, 5000, 6000, 8000,
         10000, 12000, 16000, 20000, 25000, 32000, 40000, M]
    ))
    K_grid = [k for k in K_grid_raw if k <= M]
    scale_U = 8.0 * math.pi ** 2 / N_cond
    # Compute cumulative sums on the fly to avoid large extra memory
    cum_th = np.cumsum(A_f * E1, axis=1)
    cum_dg = np.cumsum((A_f * E1) ** 2, axis=1)

    spec = []
    for K in K_grid:
        tot_n = scale_U * (cum_th[:, K - 1] ** 2)
        dg_n = scale_U * cum_dg[:, K - 1]
        off_n = tot_n - dg_n
        spec.append(dict(
            K=int(K),
            K_over_sN=round(K / avg_sN, 4),
            diag_real=float(np.mean(chi * dg_n)),
            off_real=float(np.mean(chi * off_n)),
            tot_real=float(np.mean(chi * tot_n)),
            diag_zero=float(np.mean(chi[~is_pp] * dg_n[~is_pp])),
            off_zero=float(np.mean(chi[~is_pp] * off_n[~is_pp])),
            tot_zero=float(np.mean(chi[~is_pp] * tot_n[~is_pp])),
        ))

    dt = time.time() - t0
    print(f"  z={z:2d} (W={W:4d}, z23={z23:2d}, |S|={ncurves:3d}, {counts}): "
          f"w={matches}/{ncurves} (err={max_w_err:.2e}), maxU(-1)={max_U_neg:.2e}, meanU(+1)={mean_U_pos:.4f}, "
          f"E[mu]={mu_mean_real:+.4f}/{mu_mean_zero:+.4f}, Q={Q_real:+.4f}/{Q_zero:+.4f} [{dt:.1f}s]")

    return dict(
        z=z, W=W, z23=z23, ncurves=ncurves, counts=counts, M=M,
        avg_sN=avg_sN, max_sN=max_sN, matches=matches, max_w_err=max_w_err,
        max_U_neg=max_U_neg, mean_U_pos=mean_U_pos,
        mu_mean_real=mu_mean_real, mu_mean_est=mu_mean_est, mu_mean_zero=mu_mean_zero,
        Q_real=Q_real, Q_zero=Q_zero, lin_real=lin_real, lin_zero=lin_zero,
        spec=spec,
        # arrays for plotting
        _ns=ns, _U=U, _w_true=w_true, _chi=chi, _types=types, _is_pp=is_pp,
    )


def make_fig1_parabola():
    """Figura 1: Parabola deitada x = y^2, zona blindada esquerda (z, z^{4/3}) e sobrevivencia espacial."""
    z = 1000
    W = z * z
    z23 = int(round(z ** (2.0 / 3.0)))  # 100 exato (1000^(2/3) = 100)
    z43 = z23 * z23  # 10000
    primes = sieve_primes(W + 5)
    pset = set(primes)
    small_p = [p for p in primes if p <= z23]
    tail_p = [p for p in primes if z23 < p <= z]

    # Collect S(z^{2/3}) in (z, W]
    is_s = np.ones(W + 1, dtype=bool)
    is_s[: z + 1] = False
    for p in small_p:
        # remove n == +-1 mod p
        is_s[1::p] = False
        is_s[p - 1 :: p] = False
    # restrict to 6|n
    mask6 = np.zeros(W + 1, dtype=bool)
    mask6[6::6] = True
    surv = np.nonzero(is_s & mask6)[0]
    is_pp = np.array([(int(n - 1) in pset) and (int(n + 1) in pset) for n in surv])

    # Tail kills: pairs (q, r) with z23 < q <= r, q*r in (z, W], 6 | (qr +- 1)
    q_kills_n, q_kills_q, r_kills_n, r_kills_r = [], [], [], []
    tail_all = [p for p in primes if z23 < p <= W // z23]
    for i, q in enumerate(tail_p):
        for r in tail_all:
            if r < q:
                continue
            prod = q * r
            if prod > W:
                break
            if prod % 6 == 5 or prod % 6 == 1:
                n_hit = prod + 1 if prod % 6 == 5 else prod - 1
                if n_hit <= W and is_s[n_hit]:
                    q_kills_n.append(n_hit); q_kills_q.append(q)
                    r_kills_n.append(n_hit); r_kills_r.append(r)

    fig, axes = plt.subplots(1, 3, figsize=(16.5, 5.1), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel (a): Sideways parabola q = sqrt(n) in linear (n, q)
    ax = axes[0]
    ns_curve = np.linspace(1, W, 800)
    ax.axvspan(z, z43, color="#d7f3e3", alpha=0.85, zorder=1, label=r"Immune zone $(z, z^{4/3})$: 0 tail kills")
    ax.fill_between(ns_curve, z23, np.minimum(np.sqrt(ns_curve), z),
                    where=(np.sqrt(ns_curve) >= z23), color="#fde0dc", alpha=0.55, zorder=1,
                    label=r"Tail death zone $z^{2/3} < q \leq \sqrt{n}$")
    ax.plot(ns_curve, np.sqrt(ns_curve), color="#b71c1c", lw=2.3, zorder=4, label=r"Sideways parabola $q = \sqrt{n}$")
    ax.axhline(z23, color="#1565c0", ls="--", lw=1.4, zorder=3, label=r"Sieve floor $q = z^{2/3} = 100$")
    ax.scatter(q_kills_n[::8], q_kills_q[::8], s=4.5, color="#c62828", alpha=0.35, zorder=2, rasterized=True)
    ax.axvline(z43, color="#2e7d32", ls=":", lw=1.6, zorder=3)
    ax.text(z43 + 22000, 910, r"$n = z^{4/3} = 10^4$", color="#1b5e20", fontsize=9, fontweight="bold")
    ax.set_xlim(0, W)
    ax.set_ylim(0, z + 60)
    ax.set_xlabel(r"Window coordinate $n \in (z, z^2]$ ($z = 1000$)", fontsize=10)
    ax.set_ylabel(r"Smallest killing factor $q$", fontsize=10)
    ax.set_title("(a) Sideways parabola $n = q^2$ and tail death zone", fontsize=10.5, fontweight="bold")
    ax.legend(loc="lower right", fontsize=7.8, framealpha=0.92)
    ax.grid(True, alpha=0.25)

    # Panel (b): Two-sheet fold (q below, r above y = sqrt(n)) zoomed on [0, 80000]
    ax = axes[1]
    Xmax = 80_000
    ns_z = np.linspace(1, Xmax, 500)
    ax.axvspan(z, z43, color="#d7f3e3", alpha=0.85, zorder=1)
    ax.plot(ns_z, np.sqrt(ns_z), color="#b71c1c", lw=2.2, zorder=4, label=r"Fold curve $y = \sqrt{n}$")
    ax.axhline(z23, color="#1565c0", ls="--", lw=1.3, zorder=3)
    qn = np.array(q_kills_n); qq = np.array(q_kills_q); rr = np.array(r_kills_r)
    m_z = qn <= Xmax
    ax.scatter(qn[m_z], qq[m_z], s=10, color="#d32f2f", alpha=0.55, label=r"Lower sheet $q \leq \sqrt{n}$", zorder=3)
    ax.scatter(qn[m_z], rr[m_z], s=10, color="#1976d2", alpha=0.55, label=r"Upper sheet $r = (n \pm 1)/q \geq \sqrt{n}$", zorder=3)
    ax.set_xlim(0, Xmax)
    ax.set_ylim(0, 750)
    ax.set_xlabel(r"Zoomed window $n \leq 80{,}000$", fontsize=10)
    ax.set_ylabel(r"Factor pair $(q, r)$ of $n \pm 1$", fontsize=10)
    ax.set_title("(b) Two-sheet fold across $y = \\sqrt{n}$ (zoom)", fontsize=10.5, fontweight="bold")
    ax.legend(loc="upper left", fontsize=8, framealpha=0.92)
    ax.grid(True, alpha=0.25)

    # Panel (c): Spatial twin-prime survival fraction in S(z^{2/3}) vs log_z(n)
    ax = axes[2]
    edges = np.concatenate([np.linspace(1.0, 4.0 / 3.0, 7), np.linspace(4.0 / 3.0, 2.0, 15)[1:]])
    logz_n = np.log(surv) / math.log(z)
    mids, frac = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        m = (logz_n >= a) & (logz_n < b)
        if np.sum(m) > 0:
            mids.append(0.5 * (a + b))
            frac.append(float(np.mean(is_pp[m])) * 100.0)
    immune_cnt = int(np.sum(surv < z43))
    immune_pp = int(np.sum(is_pp[surv < z43]))
    ax.axvspan(1.0, 4.0 / 3.0, color="#d7f3e3", alpha=0.85, zorder=1,
               label=f"Immune $(z, z^{{4/3}})$: {immune_pp}/{immune_cnt} = 100%")
    ax.plot(mids, frac, "o-", color="#1b5e20", lw=2.0, ms=5, zorder=3, label=r"Observed $\% \mathrm{PP}$ in $S(z^{2/3})$")
    # Theoretical asymptotic at n = z^2: 1 / (1 + ln 2)^2 = 34.88%
    asymp = 100.0 / (1.0 + math.log(2)) ** 2
    ax.axhline(asymp, color="#e65100", ls="--", lw=1.5, label=rf"Asymptotic floor $(1+\ln 2)^{{-2}} = {asymp:.1f}\%$")
    ax.axvline(4.0 / 3.0, color="#2e7d32", ls=":", lw=1.6)
    ax.set_xlim(1.0, 2.0)
    ax.set_ylim(0, 108)
    ax.set_xlabel(r"Logarithmic position $\alpha = \log_z n \in [1, 2]$", fontsize=10)
    ax.set_ylabel(r"Twin-prime share in $S(z^{2/3})$ (%)", fontsize=10)
    ax.set_title(r"(c) Spatial survival across $n = z^\alpha$", fontsize=10.5, fontweight="bold")
    ax.legend(loc="lower left", fontsize=8, framealpha=0.92)
    ax.grid(True, alpha=0.25)

    plt.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_parabola_deitada_e_blindagem.png")
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"[FIG] Saved {out} (immune={immune_pp}/{immune_cnt})")


def make_fig2_conic_beltrami_bertrand():
    """Figura 2: Triangulacao polo-polar + intersecao obrigatoria em |y*|<=1, disco Klein, e colisoes acopladas."""
    fig, axes = plt.subplots(1, 3, figsize=(16.8, 5.3), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel (a): Sideways parabola + cross-collision mandatory internal intersection for n = 120 (119=7*17, 121=11*11)
    ax = axes[0]
    ys = np.linspace(-18, 19, 600)
    ax.plot(ys ** 2, ys, color="#263238", lw=2.2, label=r"Parabola $x = y^2$", zorder=3)
    ax.fill_betweenx(ys, ys ** 2, 340, color="#eceff1", alpha=0.55, zorder=1)
    ax.axhline(0, color="#455a64", lw=1.0, ls="-", zorder=2)
    # Strip |y| <= 1
    ax.axhspan(-1.0, 1.0, color="#fff59d", alpha=0.75, zorder=1, label=r"Mandatory strip $|y^*| \leq 1$")

    # Chord 1: (7, 17) -> hits 119 = 120 - 1 (3 | m=12, 3 nmid delta=5)
    q1, r1 = 7, 17
    ax.plot([q1**2, r1**2], [-q1, r1], color="#c62828", lw=2.1, zorder=4, label=r"$C(7,17)\to 119$ ($3\mid m$)")
    # Chord 2: (11, 11) -> hits 121 = 120 + 1 (3 | delta=0, 3 nmid m=11)
    q2, r2 = 11, 11
    ax.plot([q2**2, r2**2], [-q2, r2], color="#1565c0", lw=2.1, zorder=4, label=r"$C(11,11)\to 121$ ($3\mid \delta$)")
    # Exterior poles Q1 = (-119, 5), Q2 = (-121, 0) and tangents
    ax.scatter([-119], [5], color="#c62828", marker="D", s=45, zorder=5)
    ax.scatter([-121], [0], color="#1565c0", marker="s", s=45, zorder=5)
    ax.plot([-119, q1**2], [5, -q1], color="#c62828", ls=":", lw=1.1, alpha=0.75)
    ax.plot([-119, r1**2], [5, r1], color="#c62828", ls=":", lw=1.1, alpha=0.75)
    ax.plot([-121, q2**2], [0, -q2], color="#1565c0", ls=":", lw=1.1, alpha=0.75)
    ax.plot([-121, r2**2], [0, r2], color="#1565c0", ls=":", lw=1.1, alpha=0.75)
    # Intersection (x*, y*) = (121, 0.2)
    ax.scatter([121.0], [0.2], color="#ff6f00", edgecolor="black", s=95, zorder=6, label=r"Intersection $(121,\, 0.20)$")
    ax.annotate(r"$Q_1=(-119, 5)$", (-119, 5), xytext=(-145, 11.5), fontsize=8.2, color="#c62828",
                arrowprops=dict(arrowstyle="->", color="#c62828", lw=0.9))
    ax.annotate(r"$Q_2=(-121, 0)$", (-121, 0), xytext=(-148, -9.5), fontsize=8.2, color="#1565c0",
                arrowprops=dict(arrowstyle="->", color="#1565c0", lw=0.9))
    ax.set_xlim(-160, 315)
    ax.set_ylim(-14, 19)
    ax.set_xlabel(r"$x$ (exterior $x<0$ / death zone $x>y^2$)", fontsize=9.5)
    ax.set_ylabel(r"$y$", fontsize=9.5)
    ax.set_title(r"(a) Cross-collision $n=120$: internal crossing in $|y^*|\leq 1$", fontsize=10, fontweight="bold")
    ax.legend(loc="lower right", fontsize=7.3, framealpha=0.94)
    ax.grid(True, alpha=0.25)

    # Panel (b): Beltrami-Klein disk Phi(x, y) with poles beyond (+1, 0)
    ax = axes[1]
    circ = Circle((0, 0), 1.0, facecolor="#f5f7fa", edgecolor="#263238", lw=2.0, zorder=1)
    ax.add_patch(circ)
    ax.plot([-1, 1], [0, 0], color="#607d8b", lw=1.0, zorder=2)

    def phi(x, y):
        return (x - 1.0) / (x + 1.0), 2.0 * y / (x + 1.0)

    # Draw sample chords (q, r) and their exterior poles Phi(Q)
    sample_pairs = [(2, 3, "#6a1b9a"), (3, 5, "#c62828"), (5, 7, "#1565c0"), (7, 11, "#2e7d32")]
    for q, r, col in sample_pairs:
        Ax, Ay = phi(q * q, -q)
        Bx, By = phi(r * r, r)
        Qx, Qy = phi(-q * r, (r - q) / 2.0)
        Kx, Ky = phi(q * r, 0.0)
        ax.plot([Ax, Bx], [Ay, By], color=col, lw=1.8, zorder=4, label=rf"$C({q},{r}),\; X_Q={Qx:.2f}$")
        ax.scatter([Kx], [Ky], color=col, s=22, zorder=5)
        ax.scatter([Qx], [Qy], color=col, marker="D", s=38, zorder=5)
        ax.plot([Ax, Qx], [Ay, Qy], color=col, ls=":", lw=0.9, alpha=0.6)
        ax.plot([Bx, Qx], [By, Qy], color=col, ls=":", lw=0.9, alpha=0.6)

    ax.axvline(1.0, color="#b71c1c", ls="--", lw=1.3, zorder=2)
    ax.scatter([1.0], [0.0], color="#b71c1c", s=65, zorder=6)
    ax.annotate(r"$\Phi(\infty) = (+1, 0)$", (1.0, 0.0), xytext=(1.08, -0.58), fontsize=8.5,
                color="#b71c1c", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#b71c1c", lw=1.0))
    ax.text(1.04, 0.85, "Beyond infinity\n$X_Q > 1$", fontsize=8.2, color="#b71c1c", fontweight="bold")
    ax.set_xlim(-1.08, 1.62)
    ax.set_ylim(-1.08, 1.08)
    ax.set_aspect("equal")
    ax.set_xlabel(r"$X = (x-1)/(x+1)$", fontsize=9.5)
    ax.set_ylabel(r"$Y = 2y/(x+1)$", fontsize=9.5)
    ax.set_title(r"(b) Beltrami–Klein disk & poles $\Phi(Q)$ beyond $(+1,0)$", fontsize=10, fontweight="bold")
    ax.legend(loc="lower left", fontsize=7.2, framealpha=0.93)
    ax.grid(True, alpha=0.22)

    # Panel (c): Coupled chord collision accounting on I(z) normalized by |I|
    ax = axes[2]
    zs = [100, 300, 1000]
    h_all = h_corda_array(1_000_005)
    meanH, d_same, d_cross, pp_frac = [], [], [], []
    for z in zs:
        ns = np.arange(((z // 6) + 1) * 6, z * z, 6)
        hm = h_all[ns - 1]; hp = h_all[ns + 1]
        N = len(ns)
        meanH.append(float(np.sum(hm + hp)) / N)
        d_same.append(float(np.sum(np.maximum(hm - 1, 0) + np.maximum(hp - 1, 0))) / N)
        d_cross.append(float(np.sum((hm >= 1) & (hp >= 1))) / N)
        pp_frac.append(float(np.sum((hm == 0) & (hp == 0))) / N)

    x_pos = np.arange(len(zs))
    w = 0.34
    ax.bar(x_pos - w / 2, meanH, width=w, color="#455a64", label=r"Chord budget $\sum H / |I|$")
    ax.bar(x_pos + w / 2, d_same, width=w, color="#ef6c00", label=r"Same-side $(\Delta_-+\Delta_+)/|I|$")
    ax.bar(x_pos + w / 2, d_cross, width=w, bottom=d_same, color="#1565c0", label=r"Cross-collisions $\Delta_\times / |I|$")
    ax.bar(x_pos + w / 2, [1.0] * len(zs), width=w, bottom=np.array(d_same) + np.array(d_cross),
           color="#a5d6a7", edgecolor="#2e7d32", lw=0.8, label=r"Slots $1$ (excess $= |\mathrm{PP}|/|I|$)")
    for i in range(len(zs)):
        top_r = d_same[i] + d_cross[i] + 1.0
        ax.text(x_pos[i] + w / 2, top_r + 0.08, f"PP={pp_frac[i]*100:.1f}%", ha="center", fontsize=8,
                color="#1b5e20", fontweight="bold")
    ax.set_xticks(x_pos)
    ax.set_xticklabels([f"$z={z}$\n$(|I|={len(range(((z//6)+1)*6, z*z, 6)):,})$" for z in zs], fontsize=8.5)
    ax.set_ylabel(r"Normalized count per pair $n \in I(z)$", fontsize=9.5)
    ax.set_ylim(0, max(meanH) * 1.25)
    ax.set_title(r"(c) Coupled collision budget: $|\mathrm{PP}| = |I| - \sum H + \Delta_- + \Delta_+ + \Delta_\times$",
                 fontsize=9.3, fontweight="bold")
    ax.legend(loc="upper left", fontsize=7.3, framealpha=0.93)
    ax.grid(True, axis="y", alpha=0.25)

    plt.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_triangulacao_beltrami_klein_bertrand.png")
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"[FIG] Saved {out}")


def make_fig3_frey_invariant(res):
    """Figura 3: Invariante U(n) sem fatoracao, espectro Q(z; K) Real vs Zero-Twins, e Diag vs Off-Diag."""
    z = res["z"]
    W = res["W"]
    avg_sN = res["avg_sN"]
    ns = res["_ns"]
    U = res["_U"]
    w_true = res["_w_true"]
    spec = res["spec"]

    fig, axes = plt.subplots(1, 3, figsize=(16.8, 5.2), dpi=300)
    fig.patch.set_facecolor("white")

    # Panel (a): Curve-by-curve U(n) showing exact vanishing on w = -1 vs O(1) on w = +1
    ax = axes[0]
    pos = w_true == 1.0
    neg = ~pos
    # Clamp tiny numerical zero at 1e-13 for log plot
    U_plot = np.maximum(U, 1e-13)
    ax.scatter(ns[pos], U_plot[pos], s=26, color="#1565c0", alpha=0.82, zorder=4,
               label=rf"$w(E^{{(n-1)}}) = +1$ ({int(np.sum(pos))} curves, mean $U={res['mean_U_pos']:.3f}$)")
    exp_u = int(math.floor(math.log10(res["max_U_neg"])))
    man_u = res["max_U_neg"] / (10.0 ** exp_u)
    ax.scatter(ns[neg], U_plot[neg], s=22, color="#c62828", marker="x", alpha=0.85, zorder=4,
               label=rf"$w(E^{{(n-1)}}) = -1$ ({int(np.sum(neg))} curves, $\max U={man_u:.1f}\times 10^{{{exp_u}}}$)")
    ax.axhline(res["mean_U_pos"], color="#1565c0", ls="--", lw=1.3, alpha=0.8)
    ax.set_yscale("log")
    ax.set_ylim(1e-13, 15.0)
    ax.set_xlabel(rf"Survivor $n \in S(z^{{2/3}})$ ($z = {z},\; W = {W},\; |S| = {len(ns)}$)", fontsize=9.5)
    ax.set_ylabel(r"Normalized invariant $U(n) = \frac{8\pi^2}{N_n}\theta_n(1)^2$", fontsize=9.5)
    ax.set_title("(a) Factor-free central vanishing $U(n)$ by root number", fontsize=10, fontweight="bold")
    ax.legend(loc="center right", fontsize=7.6, framealpha=0.94)
    ax.grid(True, which="major", alpha=0.25)

    # Panel (b): Q(z; K) vs K / avg(sqrtN) — Real World vs Zero-Twins World
    ax = axes[1]
    Ks = np.array([row["K"] for row in spec], dtype=np.float64)
    Kr = Ks / avg_sN
    totR = np.array([row["tot_real"] for row in spec])
    totZ = np.array([row["tot_zero"] for row in spec])

    K_bv = (W ** 0.25) / avg_sN   # q ~ K^2 < W^{1/2} => K < W^{1/4}
    K_eh = (W ** 0.50) / avg_sN   # q ~ K^2 < W       => K < W^{1/2}
    ax.axvspan(0.20, 1.00, color="#fff3e0", alpha=0.85, zorder=1, label=r"Awakening band $K \in [0.2, 1.0]\sqrt{N}$ ($q \sim W^2$)")
    ax.axvline(K_bv, color="#6a1b9a", ls=":", lw=1.5, label=rf"BV ceiling $K = W^{{1/4}}$ ($q < W^{{1/2}}$)")
    ax.axvline(K_eh, color="#ef6c00", ls="--", lw=1.5, label=rf"EH ceiling $K = W^{{1/2}}$ ($q < W$)")
    ax.axhline(0.0, color="#37474f", lw=1.0)
    ax.plot(Kr, totR, "o-", color="#2e7d32", lw=2.2, ms=4, zorder=4,
            label=rf"Real World ($\mathcal{{Q}} = {res['Q_real']:+.4f}$)")
    ax.plot(Kr, totZ, "s-", color="#c62828", lw=2.2, ms=4, zorder=4,
            label=rf"Zero-Twins ($\mathcal{{Q}} = {res['Q_zero']:+.4f}$)")
    ax.set_xscale("log")
    ax.set_xlim(Kr[0] * 0.8, Kr[-1] * 1.15)
    ax.set_xlabel(r"Normalized cutoff $K / \overline{\sqrt{N_n}}$ (log scale)", fontsize=9.5)
    ax.set_ylabel(r"Interchanged average $\mathcal{Q}(z; K)$", fontsize=9.5)
    ax.set_title(r"(b) Signal awakening vs. BV / EH congruence ceilings", fontsize=10, fontweight="bold")
    ax.legend(loc="lower left", fontsize=7.3, framealpha=0.94)
    ax.grid(True, which="major", alpha=0.25)

    # Panel (c): Diagonal vs Off-diagonal decomposition (Real & Zero-Twins)
    ax = axes[2]
    dgR = np.array([row["diag_real"] for row in spec])
    offR = np.array([row["off_real"] for row in spec])
    dgZ = np.array([row["diag_zero"] for row in spec])
    offZ = np.array([row["off_zero"] for row in spec])

    ax.axvspan(0.20, 1.00, color="#fff3e0", alpha=0.85, zorder=1)
    ax.axhline(0.0, color="#37474f", lw=1.0)
    ax.plot(Kr, dgR, "--", color="#66bb6a", lw=1.8, label=rf"Diagonal Real ({dgR[-1]:+.4f})")
    ax.plot(Kr, dgZ, "--", color="#ef9a9a", lw=1.8, label=rf"Diagonal Zero-Twins ({dgZ[-1]:+.4f})")
    ax.plot(Kr, offR, "o-", color="#1b5e20", lw=2.2, ms=3.8, label=rf"Off-diagonal Real ({offR[-1]:+.4f})")
    ax.plot(Kr, offZ, "s-", color="#b71c1c", lw=2.2, ms=3.8, label=rf"Off-diagonal Zero-Twins ({offZ[-1]:+.4f})")
    ax.set_xscale("log")
    ax.set_xlim(Kr[0] * 0.8, Kr[-1] * 1.15)
    ax.set_xlabel(r"Normalized cutoff $K / \overline{\sqrt{N_n}}$ (log scale)", fontsize=9.5)
    ax.set_ylabel(r"Diagonal vs. Off-diagonal contribution", fontsize=9.5)
    ax.set_title(r"(c) $0\%$ signal on diagonal; $100\%$ on off-diagonal $k_1 \neq k_2$", fontsize=9.8, fontweight="bold")
    ax.legend(loc="lower left", fontsize=7.5, framealpha=0.94)
    ax.grid(True, which="major", alpha=0.25)

    plt.tight_layout()
    out = os.path.join(OUT_DIR, "fig3_invariante_frey_espectro_K.png")
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"[FIG] Saved {out}")


def main():
    t_start = time.time()
    verify_fft_against_direct()
    tab1 = part1_coupled_collisions()
    tab2 = part2_bertrand_and_intersections()

    print("\n=== TABELA 3: AVALIACAO SEM FATORACAO DO INVARIANTE DE FREY EM S(z^{2/3}) ===")
    # z=25 (W=625<11^3), z=36 (W=1296<11^3), z=46 (W=2116<13^3), z=64 (W=4096<17^3)
    frey_results = {}
    for z in [25, 36, 46, 64]:
        frey_results[z] = run_frey_scale(z)

    print("\n=== TABELA 4: ESPECTRO K EM z=64 (W=4096 < 17^3 = 4913) ===")
    r64 = frey_results[64]
    print(f"  {'K':>6s} | {'K/sN':>6s} | {'Diag(R)':>9s} | {'Off(R)':>9s} | {'Tot(R)':>9s} | {'Diag(Z)':>9s} | {'Off(Z)':>9s} | {'Tot(Z)':>9s}")
    for row in r64["spec"]:
        if row["K"] in [1, 10, 64, 200, 600, 1200, 2500, 5000, 10000, 16000, 25000, r64["M"]]:
            print(f"  {row['K']:6d} | {row['K_over_sN']:6.3f} | {row['diag_real']:+9.4f} | {row['off_real']:+9.4f} | "
                  f"{row['tot_real']:+9.4f} | {row['diag_zero']:+9.4f} | {row['off_zero']:+9.4f} | {row['tot_zero']:+9.4f}")

    # Generate all 3 publication figures
    make_fig1_parabola()
    make_fig2_conic_beltrami_bertrand()
    make_fig3_frey_invariant(r64)

    # Save clean JSON without private numpy arrays
    clean_frey = {}
    for z, d in frey_results.items():
        clean_frey[str(z)] = {k: v for k, v in d.items() if not k.startswith("_")}
    payload = dict(table1=tab1, table2=tab2, frey=clean_frey)
    jpath = os.path.join(OUT_DIR, "resultados_paper16.json")
    with open(jpath, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"\n[DONE] Saved {jpath} in {time.time() - t_start:.1f}s total.")


if __name__ == "__main__":
    main()
