# Paper 16: Conic Triangulation, Coupled Chord Collisions, Bertrand–Klein Measures, and Factor-Free Frey Modular Averages on the $(z^{2/3}, z]$ Twin-Prime Tail

Leonardo Arzeno, v1.0, 8 December 2026.

Zenodo: [10.5281/zenodo.24977045](https://doi.org/10.5281/zenodo.24977045) (open access, CC BY 4.0). Continues Paper 15 v2, [10.5281/zenodo.24960068](https://doi.org/10.5281/zenodo.24960068).

## Contents

| Path | What it is |
|---|---|
| `Paper16_Conic_Triangulation_Chord_Collisions_Frey_Theta_Frontier.tex` / `.pdf` | the paper (11 pages) |
| `figures/` | the three figures, produced by `scripts/certifica_paper16.py` |
| `lean/GeometriaConicaParabola.lean` | 667 lines, 26 theorems (parabola, poles, Beltrami–Klein disk, collisions, Bertrand/Crofton) |
| `lean/InvarianteFreySemFatoracao.lean` | 347 lines, 17 theorems (four-cell identities, Atkin–Lehner consequences, sum interchange, conductor bounds) |
| `lean/lean-toolchain`, `lean/lake-manifest.json` | toolchain (Lean 4.32.0) and dependency pins of the project used to compile |
| `scripts/certifica_paper16.py`, `scripts/resultados_paper16.json` | reproduces every table and figure; the JSON is its output |
| `verificacao/` | independent checks made before release (see below) |

## What is formally verified and what is not

- Both Lean modules import only Mathlib. They compile with exit code 0, no warnings, no `sorry`, and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
- Not formalized; these enter as cited facts or as explicit hypotheses:
  - the Hardy–Littlewood-predicted cell shares of $S(z^{2/3})$;
  - the Elliott–Halberstam marginal bounds;
  - the modularity of the Frey curves: conductor $32(n^2-1)$, root number $-\left(\frac{-2}{n-1}\right)\mu(n-1)\mu(n+1)$, and the Atkin–Lehner transformation, which is the Lean hypothesis `SatisfazAtkinLehner`.

## How to compile

Lean: in any Lake project on `leanprover/lean4:v4.32.0` with Mathlib pinned as in `lean/lake-manifest.json`, run

```
lake exe cache get
lake env lean lean/GeometriaConicaParabola.lean
lake env lean lean/InvarianteFreySemFatoracao.lean
```

Numerics (Python 3 with numpy and matplotlib; about 100 s):

```
python scripts/certifica_paper16.py
```

This writes `resultados_paper16.json` and the three figures next to the script.

## Independent checks (`verificacao/`)

| Script | Checks | Result |
|---|---|---|
| `confere_frey_pari.py` (needs `cypari2`) | conductor and root number with PARI/GP | 554/554 curves, $6 \mid n \le 4000$, $n\pm1$ squarefree |
| `confere_secoes_2_3.py` | the collision table ($z = 100, 300, 1000$), the immune strip, the cross-collision pairs | all equal to the paper |
| `confere_bertrand_mc.py` | Monte Carlo for Bertrand's crossing probabilities | M1 1/3, M2 1/2, M3 0.37500 ± 0.00005 |

Running `scripts/certifica_paper16.py` again reproduces `resultados_paper16.json` with no differences.

## Zenodo records and commits

Each Zenodo record below corresponds to the source state of the commit next to it.

| Zenodo record | Commit |
|---|---|
| [10.5281/zenodo.24977045](https://doi.org/10.5281/zenodo.24977045) (Paper 16 v1.0.0) | [`7f3e110f64f02f3a6b301650af720f1b36fd85e7`](https://github.com/LeonardoArzeno/paper16-conic-chord-frey-tail/tree/7f3e110f64f02f3a6b301650af720f1b36fd85e7) (tag `v1.0.0`) |
