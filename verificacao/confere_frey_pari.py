# Conferencia independente (PARI) do condutor e do numero raiz das curvas de Frey do Paper 16.
# E^(m): y^2 = x(x - m)(x + 2), m = n - 1, 6 | n, n - 1 e n + 1 livres de quadrados.
import cypari2, sys
pari = cypari2.Pari()
pari.allocatemem(2*10**9)
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
tot = ok_N = ok_w = 0
falhas = []
for n in range(6, NMAX + 1, 6):
    m = n - 1
    if not (pari.issquarefree(m) and pari.issquarefree(m + 2)):
        continue
    E = pari.ellinit([0, 2 - m, 0, -2 * m, 0])
    N = int(pari.ellglobalred(E)[0])
    w = int(pari.ellrootno(E))
    mu2 = int(pari.moebius(m)) * int(pari.moebius(m + 2))
    w_formula = -int(pari.kronecker(-2, m)) * mu2
    tot += 1
    ok_N += (N == 32 * (n * n - 1))
    ok_w += (w == w_formula)
    if N != 32 * (n * n - 1) or w != w_formula:
        falhas.append((n, N, 32 * (n * n - 1), w, w_formula))
print(f"n <= {NMAX}, 6|n, n+-1 livres de quadrados: {tot} curvas")
print(f"condutor = 32(n^2-1): {ok_N}/{tot}")
print(f"w = -(-2/(n-1)) mu(n-1) mu(n+1): {ok_w}/{tot}")
print("primeiras falhas:", falhas[:10])
