# Monte Carlo: probabilidade de duas cordas aleatorias independentes do circulo unitario se cruzarem.
import numpy as np
rng = np.random.default_rng(20261208); N = 4_000_000
def endpoints_M1(n):
    a, b = rng.uniform(0, 2*np.pi, n), rng.uniform(0, 2*np.pi, n); return a, b
def endpoints_from_pd(p, phi):
    al = np.arccos(p); return phi - al, phi + al
def M2(n):  # distancia ao centro uniforme em [0,1], direcao uniforme
    return endpoints_from_pd(rng.uniform(0, 1, n), rng.uniform(0, 2*np.pi, n))
def M3(n):  # ponto medio uniforme no disco
    return endpoints_from_pd(np.sqrt(rng.uniform(0, 1, n)), rng.uniform(0, 2*np.pi, n))
def cross(c1, c2):
    a1, b1 = np.mod(c1[0], 2*np.pi), np.mod(c1[1], 2*np.pi)
    a2, b2 = np.mod(c2[0], 2*np.pi), np.mod(c2[1], 2*np.pi)
    lo, hi = np.minimum(a1, b1), np.maximum(a1, b1)
    in1 = (a2 > lo) & (a2 < hi); in2 = (b2 > lo) & (b2 < hi)
    return np.mean(in1 != in2)
for nome, f in (("M1 extremos", endpoints_M1), ("M2 distancia", M2), ("M3 ponto medio", M3)):
    print(f"{nome}: P(cruzam) = {cross(f(N), f(N)):.4f}")
