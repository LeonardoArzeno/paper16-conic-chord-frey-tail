/-
GeometriaConicaParabola.lean — Geometria projetiva e polar da parábola deitada `x = y²`,
triangulação da zona de morte pelo exterior / além do infinito no disco de Beltrami–Klein,
separação modular dos polos e blindagem da zona esquerda `(z, z^{4/3})`.

Lean 4.32.0 + Mathlib v4.32.0 (zero `sorry`, zero warnings, axiomas padrão apenas).
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace GeometriaConicaParabola

open Real

/-! ## 1. Parábola deitada `x = y²` e crivo de cordas (Matiyasevich–Stechkin) -/

/-- Equação da corda secante que liga `(q², -q)` (ramo inferior) a `(r², +r)` (ramo superior)
da parábola deitada `x = y²`, avaliada na ordenada `y`. -/
def cordaX (q r y : ℝ) : ℝ := q ^ 2 + (r - q) * (y + q)

lemma cordaX_passa_inf (q r : ℝ) : cordaX q r (-q) = q ^ 2 := by
  unfold cordaX; ring

lemma cordaX_passa_sup (q r : ℝ) : cordaX q r r = r ^ 2 := by
  unfold cordaX; ring

/-- **Teorema da corda de Matiyasevich–Stechkin:** a corda de `(q², -q)` a `(r², +r)` cruza o eixo
horizontal `y = 0` exatamente em `x = q · r`. -/
theorem corda_parabola_intersecao_eixo (q r : ℝ) : cordaX q r 0 = q * r := by
  unfold cordaX; ring

/-- Um inteiro `k ≥ 2` é primo se e somente se nenhuma corda inteira `(q, r)` com `q, r ≥ 2`
da parábola deitada cruza o eixo `y = 0` em `k`. -/
theorem primo_iff_sem_corda {k : ℕ} (hk : 2 ≤ k) :
    k.Prime ↔ ¬ ∃ q r : ℕ, 2 ≤ q ∧ 2 ≤ r ∧ cordaX (q : ℝ) (r : ℝ) 0 = (k : ℝ) := by
  constructor
  · rintro hp ⟨q, r, hq, hr, hhit⟩
    rw [corda_parabola_intersecao_eixo] at hhit
    have hmul : q * r = k := by exact_mod_cast hhit
    rcases hp.eq_one_or_self_of_dvd q ⟨r, hmul.symm⟩ with h1 | hself
    · omega
    · subst hself
      have : q * 2 ≤ q * r := Nat.mul_le_mul_left q hr
      omega
  · intro hno
    rw [Nat.prime_def_lt']
    refine ⟨hk, fun q hq2 hqlt hdvd => ?_⟩
    obtain ⟨r, hr_eq⟩ := hdvd
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> simp_all
    apply hno
    refine ⟨q, r, hq2, hr2, ?_⟩
    rw [corda_parabola_intersecao_eixo]
    exact_mod_cast hr_eq.symm

/-- **Equivalência de Primos Gêmeos sem crivo:** para `n ≥ 3`, `(n - 1, n + 1)` é um par de primos
gêmeos se e somente se nenhuma corda inteira (`q, r ≥ 2`) da parábola deitada cruza `y = 0`
em `n - 1` nem em `n + 1`. -/
theorem gemeos_iff_sem_corda_dupla {n : ℕ} (hn : 3 ≤ n) :
    ((n - 1).Prime ∧ (n + 1).Prime) ↔
      (¬ ∃ q r : ℕ, 2 ≤ q ∧ 2 ≤ r ∧ cordaX (q : ℝ) (r : ℝ) 0 = ((n - 1 : ℕ) : ℝ)) ∧
      (¬ ∃ q r : ℕ, 2 ≤ q ∧ 2 ≤ r ∧ cordaX (q : ℝ) (r : ℝ) 0 = ((n + 1 : ℕ) : ℝ)) := by
  rw [primo_iff_sem_corda (by omega), primo_iff_sem_corda (by omega)]

/-! ## 2. Dualidade polo–polar e triangulação pelo exterior da parábola `x = y²` -/

/-- Expressão da reta tangente à parábola `x = y²` no ponto `(t², t)`: vale `0` sobre a tangente. -/
def tangenteParabola (t x y : ℝ) : ℝ := x - 2 * t * y + t ^ 2

/-- Reta polar do ponto `(x₀, y₀)` em relação à cônica `x = y²`: `x + x₀ = 2 · y₀ · y`. -/
def polarParabola (x₀ y₀ x y : ℝ) : Prop := x + x₀ = 2 * y₀ * y

/-- Polo exterior superior (acima do ramo `+y`): `P(q, r) = (q·r, (q + r)/2)`. -/
noncomputable def poloSuperior (q r : ℝ) : ℝ × ℝ := (q * r, (q + r) / 2)

/-- Polo exterior atrás do vértice (`x < 0`): `Q(q, r) = (-q·r, (r - q)/2)`. -/
noncomputable def poloAtras (q r : ℝ) : ℝ × ℝ := (-(q * r), (r - q) / 2)

/-- **Triangulação superior:** `P(q, r)` é a interseção exata das tangentes à parábola em `(q², q)` e
`(r², r)`, mora estritamente FORA da parábola (`x < y²`) para `q ≠ r`, com excesso `((r - q)/2)²`. -/
theorem poloSuperior_tangentes_e_exterior (q r : ℝ) :
    tangenteParabola q (poloSuperior q r).1 (poloSuperior q r).2 = 0 ∧
    tangenteParabola r (poloSuperior q r).1 (poloSuperior q r).2 = 0 ∧
    (poloSuperior q r).2 ^ 2 - (poloSuperior q r).1 = ((r - q) / 2) ^ 2 := by
  unfold tangenteParabola poloSuperior
  refine ⟨by ring, by ring, by ring⟩

/-- **Triangulação atrás do vértice (`x < 0`):** `Q(q, r)` é a interseção exata das tangentes em
`(q², -q)` e `(r², +r)`, mora estritamente fora da parábola no semiplano negativo (`x < 0`),
com excesso `((q + r)/2)²`. -/
theorem poloAtras_tangentes_e_exterior (q r : ℝ) :
    tangenteParabola (-q) (poloAtras q r).1 (poloAtras q r).2 = 0 ∧
    tangenteParabola r (poloAtras q r).1 (poloAtras q r).2 = 0 ∧
    (poloAtras q r).2 ^ 2 - (poloAtras q r).1 = ((q + r) / 2) ^ 2 := by
  unfold tangenteParabola poloAtras
  refine ⟨by ring, by ring, by ring⟩

/-- **Dualidade exata:** a reta polar do polo exterior `Q(q, r)` atrás do vértice coincide ponto a
ponto com a corda de Matiyasevich–Stechkin entre `(q², -q)` e `(r², +r)`, atingindo `x = +q·r`
na zona de morte (`y = 0`). -/
theorem polar_poloAtras_eq_corda (q r x y : ℝ) :
    polarParabola (poloAtras q r).1 (poloAtras q r).2 x y ↔ x = cordaX q r y := by
  unfold polarParabola poloAtras cordaX
  constructor <;> intro h <;> linarith

/-- Identidade hiperbólica ligando as ordenadas dos dois polos exteriores: `m² - δ² = q·r`. -/
theorem identidade_hiperbolica_polos (q r : ℝ) :
    (poloSuperior q r).2 ^ 2 - (poloAtras q r).2 ^ 2 = q * r := by
  unfold poloSuperior poloAtras; ring

/-! ## 3. Separação modular exata dos polos nos dois lados de `6 ∣ n` -/

/-- **Lado esquerdo (`n - 1`):** se `6 ∣ n`, `1 ≤ n` e `n - 1 = q · r` (`q ≤ r`), então
`m = (q + r)/2` e `δ = (r - q)/2` são inteiros exatos com `3 ∣ m` e `¬ 3 ∣ δ`. -/
theorem polo_lado_esquerdo_mod3 {n q r : ℕ} (hn : 1 ≤ n) (h6 : 6 ∣ n) (hq : q ≤ r)
    (hqr : q * r = n - 1) :
    2 ∣ (q + r) ∧ 2 ∣ (r - q) ∧ 3 ∣ ((q + r) / 2) ∧ ¬ 3 ∣ ((r - q) / 2) := by
  have hmod6 : (q * r) % 6 = 5 := by
    have : n % 6 = 0 := Nat.mod_eq_zero_of_dvd h6
    omega
  have hmod2 : (q % 2) * (r % 2) % 2 = 1 := by
    have h1 : (q * r) % 2 = 1 := by omega
    rwa [Nat.mul_mod] at h1
  have hmod3 : (q % 3) * (r % 3) % 3 = 2 := by
    have h1 : (q * r) % 3 = 2 := by omega
    rwa [Nat.mul_mod] at h1
  have hq2 : q % 2 = 1 := by
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with h | h <;> simp_all
  have hr2 : r % 2 = 1 := by
    have : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases this with h | h <;> simp_all
  have hqr3 : (q % 3 = 1 ∧ r % 3 = 2) ∨ (q % 3 = 2 ∧ r % 3 = 1) := by
    have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hq3 with h1 | h1 | h1 <;> rcases hr3 with h2 | h2 | h2 <;> simp_all
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rcases hqr3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases hqr3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Lado direito (`n + 1`):** se `6 ∣ n` e `n + 1 = q · r` (`q ≤ r`), então
`m = (q + r)/2` e `δ = (r - q)/2` são inteiros exatos com `3 ∣ δ` e `¬ 3 ∣ m`. -/
theorem polo_lado_direito_mod3 {n q r : ℕ} (h6 : 6 ∣ n) (hq : q ≤ r)
    (hqr : q * r = n + 1) :
    2 ∣ (q + r) ∧ 2 ∣ (r - q) ∧ ¬ 3 ∣ ((q + r) / 2) ∧ 3 ∣ ((r - q) / 2) := by
  have hmod6 : (q * r) % 6 = 1 := by
    have : n % 6 = 0 := Nat.mod_eq_zero_of_dvd h6
    omega
  have hmod2 : (q % 2) * (r % 2) % 2 = 1 := by
    have h1 : (q * r) % 2 = 1 := by omega
    rwa [Nat.mul_mod] at h1
  have hmod3 : (q % 3) * (r % 3) % 3 = 1 := by
    have h1 : (q * r) % 3 = 1 := by omega
    rwa [Nat.mul_mod] at h1
  have hq2 : q % 2 = 1 := by
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with h | h <;> simp_all
  have hr2 : r % 2 = 1 := by
    have : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases this with h | h <;> simp_all
  have hqr3 : (q % 3 = 1 ∧ r % 3 = 1) ∨ (q % 3 = 2 ∧ r % 3 = 2) := by
    have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hq3 with h1 | h1 | h1 <;> rcases hr3 with h2 | h2 | h2 <;> simp_all
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rcases hqr3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases hqr3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## 4. Completude projetiva `ℙ²` ("além do infinito") e disco de Beltrami–Klein -/

/-- Transformação projetiva `Φ : [x : y : 1] ↦ [(x - 1)/(x + 1), 2y/(x + 1)]`, que leva:
- a parábola `x = y²` no círculo unitário `X² + Y² = 1`;
- o ponto no infinito `[1 : 0 : 0]` da parábola no ponto finito `(+1, 0)`;
- a zona de morte `x > y²` no interior do disco de Beltrami–Klein `X² + Y² < 1`;
- o exterior da parábola `x < y²` no exterior do círculo `X² + Y² > 1`. -/
noncomputable def phiCirculo (x y : ℝ) : ℝ × ℝ :=
  ((x - 1) / (x + 1), 2 * y / (x + 1))

/-- Identidade exata da forma quadrática sob `Φ`:
`X² + Y² - 1 = 4(y² - x) / (x + 1)²`. -/
theorem phiCirculo_forma_quadratica {x y : ℝ} (hx : x + 1 ≠ 0) :
    (phiCirculo x y).1 ^ 2 + (phiCirculo x y).2 ^ 2 - 1 = 4 * (y ^ 2 - x) / (x + 1) ^ 2 := by
  unfold phiCirculo
  field_simp [hx]
  ring

/-- A parábola `x = y²` vai exatamente sobre o círculo unitário `X² + Y² = 1`. -/
theorem phiCirculo_parabola_no_circulo (t : ℝ) :
    (phiCirculo (t ^ 2) t).1 ^ 2 + (phiCirculo (t ^ 2) t).2 ^ 2 = 1 := by
  have hne : t ^ 2 + 1 ≠ 0 := by positivity
  have h := phiCirculo_forma_quadratica (x := t ^ 2) (y := t) hne
  have hz : t ^ 2 - t ^ 2 = 0 := sub_self _
  rw [hz, mul_zero, zero_div] at h
  linarith

/-- Todo ponto da zona de morte (`x > y²`, `x > -1`) cai estritamente DENTRO do disco unitário. -/
theorem phiCirculo_interior_zona_morte {x y : ℝ} (hgt : y ^ 2 < x) (hx : -1 < x) :
    (phiCirculo x y).1 ^ 2 + (phiCirculo x y).2 ^ 2 < 1 := by
  have hne : x + 1 ≠ 0 := by linarith
  have h := phiCirculo_forma_quadratica (x := x) (y := y) hne
  have hneg : 4 * (y ^ 2 - x) / (x + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hne)
  linarith

/-- **Polo atrás do vértice vai "além do infinito" `(+1, 0)`:**
para todo abate `q·r > 1`, `Φ(Q(q, r))` tem abscissa `X_Q = (qr + 1)/(qr - 1) > 1` (estritamente
além da imagem `(+1, 0)` do ponto no infinito da parábola!), satisfaz inversão exata no círculo
`X_Q · X_K = 1` com o ponto de abate `K = Φ(qr, 0)`, e excesso radial `((q + r)/(qr - 1))² > 0`. -/
theorem phiCirculo_poloAtras_alem_infinito {q r : ℝ} (hqr : 1 < q * r) :
    (phiCirculo (poloAtras q r).1 (poloAtras q r).2).1 = (q * r + 1) / (q * r - 1) ∧
    1 < (phiCirculo (poloAtras q r).1 (poloAtras q r).2).1 ∧
    (phiCirculo (poloAtras q r).1 (poloAtras q r).2).1 * (phiCirculo (q * r) 0).1 = 1 ∧
    (phiCirculo (poloAtras q r).1 (poloAtras q r).2).1 ^ 2 +
      (phiCirculo (poloAtras q r).1 (poloAtras q r).2).2 ^ 2 - 1 =
      ((q + r) / (q * r - 1)) ^ 2 := by
  have hne1 : -(q * r) + 1 ≠ 0 := by linarith
  have hne2 : q * r - 1 ≠ 0 := by linarith
  have hne3 : q * r + 1 ≠ 0 := by linarith
  have hX : (phiCirculo (poloAtras q r).1 (poloAtras q r).2).1 = (q * r + 1) / (q * r - 1) := by
    unfold phiCirculo poloAtras; field_simp [hne1, hne2]; ring
  have hgt1 : 1 < (q * r + 1) / (q * r - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hinv : (q * r + 1) / (q * r - 1) * (phiCirculo (q * r) 0).1 = 1 := by
    unfold phiCirculo; field_simp [hne2, hne3]
  have hquad := phiCirculo_forma_quadratica (x := (poloAtras q r).1) (y := (poloAtras q r).2) hne1
  have hrad : 4 * ((poloAtras q r).2 ^ 2 - (poloAtras q r).1) / ((poloAtras q r).1 + 1) ^ 2 =
      ((q + r) / (q * r - 1)) ^ 2 := by
    unfold poloAtras; field_simp [hne1, hne2]; ring
  exact ⟨hX, hX ▸ hgt1, hX ▸ hinv, hquad.trans hrad⟩

/-- **Métrica hiperbólica de Beltrami–Klein no eixo real da parábola:**
a distância de Cayley–Klein de `Φ(1, 0) = (0, 0)` até `Φ(x, 0)` é exatamente `(1/2) log x`! -/
noncomputable def distKlein (x : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + (phiCirculo x 0).1) / (1 - (phiCirculo x 0).1))

theorem metrica_klein_eq_meio_log {x : ℝ} (hx : 0 < x) :
    distKlein x = (1 / 2) * Real.log x := by
  unfold distKlein phiCirculo
  have hne : x + 1 ≠ 0 := by linarith
  have hrat : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp [hne]; ring
  rw [hrat]

/-- A métrica de Beltrami–Klein transforma multiplicação na zona de morte em adição exata. -/
theorem metrica_klein_mul {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    distKlein (q * r) = distKlein q + distKlein r := by
  rw [metrica_klein_eq_meio_log (mul_pos hq hr), metrica_klein_eq_meio_log hq,
    metrica_klein_eq_meio_log hr, Real.log_mul hq.ne' hr.ne']
  ring

/-! ## 5. Blindagem exata à esquerda da parábola (`n < y²`): zero abates na cauda `(y, z]` -/

/-- **Teorema da blindagem à esquerda da parábola `n = y²`:**
se `y ≥ 1`, `n ≥ 3`, `n + 1 < (y + 1)²` (isto é, `n` está à esquerda da parábola deitada em `y + 1`)
e `gcd(n² - 1, primorial y) = 1`, então `n - 1` e `n + 1` são **automaticamente ambos primos**
(em particular, nenhum primo `q > y` da cauda consegue abater `n`). -/
theorem zona_blindada_esquerda_parabola {y n : ℕ} (hn : 3 ≤ n) (hlt : n + 1 < (y + 1) ^ 2)
    (hcop : Nat.Coprime (n ^ 2 - 1) (primorial y)) :
    (n - 1).Prime ∧ (n + 1).Prime := by
  have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
    cases n with
    | zero => omega
    | succ m =>
      have : (m + 1) ^ 2 - 1 = m * (m + 2) := by
        have h1 : m * (m + 2) + 1 = (m + 1) ^ 2 := by ring
        omega
      simpa using this
  rw [hfac] at hcop
  obtain ⟨hcop_m, hcop_p⟩ := Nat.coprime_mul_iff_left.1 hcop
  have haux : ∀ k : ℕ, 2 ≤ k → k < (y + 1) ^ 2 → Nat.Coprime k (primorial y) → k.Prime := by
    intro k hk2 hklt hkc
    by_contra hnp
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ k := Nat.minFac_dvd k
    have hpsq : p ^ 2 ≤ k := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hpy : p ≤ y := by
      by_contra hgt
      have h1 : y + 1 ≤ p := by omega
      have h2 : (y + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    have hp_prim : p ∣ primorial y := hp.dvd_primorial_iff.2 hpy
    have hp1 : p ∣ 1 := by rw [← hkc.gcd_eq_one]; exact Nat.dvd_gcd hpdvd hp_prim
    exact hp.ne_one (Nat.dvd_one.1 hp1)
  exact ⟨haux (n - 1) (by omega) (by omega) hcop_m, haux (n + 1) (by omega) hlt hcop_p⟩

/-! ## 6. Decomposição exata de colisões acopladas em `(n - 1, n + 1)` -/

/-- Multiplicidade exata de cordas de divisores da parábola deitada atingindo `k`:
`hCorda k = #{q : 2 ≤ q ≤ k, q ∣ k, q² ≤ k}` (em bijeção com pares `(q, r)` com `2 ≤ q ≤ r`, `q·r = k`). -/
def hCorda (k : ℕ) : ℕ :=
  ((Finset.Icc 2 k).filter (fun q => q ∣ k ∧ q * q ≤ k)).card

/-- Um inteiro `k ≥ 2` é primo se e somente se a multiplicidade de cordas `hCorda k` é zero. -/
theorem hCorda_eq_zero_iff_prime {k : ℕ} (hk : 2 ≤ k) :
    hCorda k = 0 ↔ k.Prime := by
  unfold hCorda
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hno
    by_contra hnp
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ k := Nat.minFac_dvd k
    have hpsq : p * p ≤ k := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hp2 : 2 ≤ p := hp.two_le
    have hpk : p ≤ k := Nat.le_of_dvd (by omega) hpdvd
    exact hno (Finset.mem_Icc.mpr ⟨hp2, hpk⟩) ⟨hpdvd, hpsq⟩
  · intro hp q hq ⟨hdvd, hsq⟩
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · omega
    · subst hself
      have : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq2
      omega

/-- Contagem de pares de buracos (gêmeos quando `h = hCorda`) na janela `I`. -/
def countPP (I : Finset ℕ) (h : ℕ → ℕ) : ℕ :=
  (I.filter (fun n => h (n - 1) = 0 ∧ h (n + 1) = 0)).card

/-- Contagem de buracos no lado esquerdo `n - 1`. -/
def countPEsq (I : Finset ℕ) (h : ℕ → ℕ) : ℕ :=
  (I.filter (fun n => h (n - 1) = 0)).card

/-- Contagem de buracos no lado direito `n + 1`. -/
def countPDir (I : Finset ℕ) (h : ℕ → ℕ) : ℕ :=
  (I.filter (fun n => h (n + 1) = 0)).card

/-- Excesso de colisões no mesmo lado esquerdo `Δ_- = ∑ (h(n - 1) - 1)_+`. -/
def deltaEsq (I : Finset ℕ) (h : ℕ → ℕ) : ℕ :=
  ∑ n ∈ I, (h (n - 1) - 1)

/-- Excesso de colisões no mesmo lado direito `Δ_+ = ∑ (h(n + 1) - 1)_+`. -/
def deltaDir (I : Finset ℕ) (h : ℕ → ℕ) : ℕ :=
  ∑ n ∈ I, (h (n + 1) - 1)

/-- Colisões cruzadas `Δ_× = #{n ∈ I : h(n - 1) ≥ 1 ∧ h(n + 1) ≥ 1}` entre as duas sub-redes. -/
def deltaCruz (I : Finset ℕ) (h : ℕ → ℕ) : ℕ :=
  (I.filter (fun n => 1 ≤ h (n - 1) ∧ 1 ≤ h (n + 1))).card

/-- Identidade de um lado só: `#(f = 0) + ∑ f = |I| + ∑ (f - 1)_+`. -/
theorem identidade_lado_unico (I : Finset ℕ) (f : ℕ → ℕ) :
    (I.filter (fun n => f n = 0)).card + ∑ n ∈ I, f n =
      I.card + ∑ n ∈ I, (f n - 1) := by
  rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> omega

/-- **Decomposição exata das colisões acopladas em `(n - 1, n + 1)`:**
`#PP(I) + ∑ (h(n - 1) + h(n + 1)) = |I| + Δ_- + Δ_+ + Δ_×`. -/
theorem decomposicao_colisoes_acopladas (I : Finset ℕ) (h : ℕ → ℕ) :
    countPP I h + ∑ n ∈ I, (h (n - 1) + h (n + 1)) =
      I.card + deltaEsq I h + deltaDir I h + deltaCruz I h := by
  unfold countPP deltaEsq deltaDir deltaCruz
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> omega

/-- **Cancelamento exato das colisões de mesmo lado (`Δ_-`, `Δ_+`):**
`#PP(I) + |I| = P_-(I) + P_+(I) + Δ_×(I)`, concentrando toda a obstrução nas colisões cruzadas. -/
theorem reducao_colisao_cruzada (I : Finset ℕ) (h : ℕ → ℕ) :
    countPP I h + I.card = countPEsq I h + countPDir I h + deltaCruz I h := by
  unfold countPP countPEsq countPDir deltaCruz
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> omega

/-- Especialização aos primos gêmeos via `hCorda`: em qualquer janela `I` com `n ≥ 3`,
`#PP(I) + |I| = #P_-(I) + #P_+(I) + Δ_×(I)`. -/
theorem gemeos_reducao_colisao_cruzada (I : Finset ℕ) (hI : ∀ n ∈ I, 3 ≤ n) :
    (I.filter (fun n => (n - 1).Prime ∧ (n + 1).Prime)).card + I.card =
      (I.filter (fun n => (n - 1).Prime)).card +
      (I.filter (fun n => (n + 1).Prime)).card +
      deltaCruz I hCorda := by
  have hred := reducao_colisao_cruzada I hCorda
  unfold countPP countPEsq countPDir at hred
  have h1 : I.filter (fun n => hCorda (n - 1) = 0 ∧ hCorda (n + 1) = 0) =
      I.filter (fun n => (n - 1).Prime ∧ (n + 1).Prime) := by
    refine Finset.filter_congr fun n hn => ?_
    have hn3 := hI n hn
    rw [hCorda_eq_zero_iff_prime (by omega), hCorda_eq_zero_iff_prime (by omega)]
  have h2 : I.filter (fun n => hCorda (n - 1) = 0) = I.filter (fun n => (n - 1).Prime) := by
    refine Finset.filter_congr fun n hn => ?_
    exact hCorda_eq_zero_iff_prime (by have := hI n hn; omega)
  have h3 : I.filter (fun n => hCorda (n + 1) = 0) = I.filter (fun n => (n + 1).Prime) := by
    refine Finset.filter_congr fun n hn => ?_
    exact hCorda_eq_zero_iff_prime (by have := hI n hn; omega)
  rw [h1, h2, h3] at hred
  exact hred

/-! ## 7. Interseção interna obrigatória das colisões cruzadas no disco de Beltrami–Klein -/

/-- Fatoração exata da altura da corda acima da parábola `x = y²`:
`cordaX q r y - y² = (y + q)(r - y)`. -/
theorem cordaX_sub_sq (q r y : ℝ) :
    cordaX q r y - y ^ 2 = (y + q) * (r - y) := by
  unfold cordaX; ring

/-- **Não-paralelismo mod 3:** duas cordas atingindo `n - 1` e `n + 1` (`6 ∣ n`) jamais têm a
mesma inclinação: seus polos `δ₁ = (r₁ - q₁)/2` e `δ₂ = (r₂ - q₂)/2` satisfazem `δ₁ ≠ δ₂`
e `|(δ₁ : ℝ) - δ₂| ≥ 1`. -/
theorem colisao_cruzada_nao_paralela {n q₁ r₁ q₂ r₂ : ℕ}
    (hn : 1 ≤ n) (h6 : 6 ∣ n)
    (hq1 : q₁ ≤ r₁) (hqr1 : q₁ * r₁ = n - 1)
    (hq2 : q₂ ≤ r₂) (hqr2 : q₂ * r₂ = n + 1) :
    (poloAtras (q₁ : ℝ) (r₁ : ℝ)).2 ≠ (poloAtras (q₂ : ℝ) (r₂ : ℝ)).2 ∧
    1 ≤ |(poloAtras (q₁ : ℝ) (r₁ : ℝ)).2 - (poloAtras (q₂ : ℝ) (r₂ : ℝ)).2| := by
  obtain ⟨_, h21, _, h31⟩ := polo_lado_esquerdo_mod3 hn h6 hq1 hqr1
  obtain ⟨_, h22, _, h32⟩ := polo_lado_direito_mod3 h6 hq2 hqr2
  set d1 : ℕ := (r₁ - q₁) / 2
  set d2 : ℕ := (r₂ - q₂) / 2
  have hd_ne : d1 ≠ d2 := fun heq => h31 (heq ▸ h32)
  have h1 : (poloAtras (q₁ : ℝ) (r₁ : ℝ)).2 = (d1 : ℝ) := by
    unfold poloAtras
    have hcast : (r₁ : ℝ) - (q₁ : ℝ) = ((r₁ - q₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hq1]
    have hmul : 2 * d1 = r₁ - q₁ := Nat.mul_div_cancel' h21
    rw [hcast, ← hmul]; push_cast; ring
  have h2 : (poloAtras (q₂ : ℝ) (r₂ : ℝ)).2 = (d2 : ℝ) := by
    unfold poloAtras
    have hcast : (r₂ : ℝ) - (q₂ : ℝ) = ((r₂ - q₂ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hq2]
    have hmul : 2 * d2 = r₂ - q₂ := Nat.mul_div_cancel' h22
    rw [hcast, ← hmul]; push_cast; ring
  rw [h1, h2]
  constructor
  · exact Nat.cast_injective.ne hd_ne
  · rcases lt_or_gt_of_ne hd_ne with hlt | hgt
    · have : (d1 : ℝ) + 1 ≤ (d2 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (d2 : ℝ) + 1 ≤ (d1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith

/-- **Intercalação obrigatória no círculo:** para qualquer colisão cruzada com `6 ∣ n` e
`2 ≤ q₁ ≤ r₁`, `2 ≤ q₂ ≤ r₂`, `q₁·r₁ = n - 1`, `q₂·r₂ = n + 1`, as extremidades no círculo
obrigatoriamente se intercalam: `(q₁ - q₂)(r₁ - r₂) < 0`. -/
theorem colisao_cruzada_intercala {n q₁ r₁ q₂ r₂ : ℕ}
    (hn : 1 ≤ n) (h6 : 6 ∣ n)
    (hq1_2 : 2 ≤ q₁) (hq1 : q₁ ≤ r₁) (hqr1 : q₁ * r₁ = n - 1)
    (hq2_2 : 2 ≤ q₂) (hq2 : q₂ ≤ r₂) (hqr2 : q₂ * r₂ = n + 1) :
    ((q₁ : ℝ) - (q₂ : ℝ)) * ((r₁ : ℝ) - (r₂ : ℝ)) < 0 := by
  have hq1_ge5 : 5 ≤ q₁ := by
    have hmod : (q₁ * r₁) % 6 = 5 := by
      have : n % 6 = 0 := Nat.mod_eq_zero_of_dvd h6
      omega
    have h2 : q₁ % 2 ≠ 0 := by
      intro h; have : (q₁ * r₁) % 2 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    have h3 : q₁ % 3 ≠ 0 := by
      intro h; have : (q₁ * r₁) % 3 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    omega
  have hr1_ge5 : 5 ≤ r₁ := le_trans hq1_ge5 hq1
  by_cases hqq : q₁ < q₂
  · have hrr : r₂ < r₁ := by
      by_contra hge
      have h1 : q₁ + 1 ≤ q₂ := hqq
      have h2 : r₁ ≤ r₂ := Nat.le_of_not_lt hge
      have hmul : (q₁ + 1) * r₁ ≤ q₂ * r₂ := Nat.mul_le_mul h1 h2
      have : q₁ * r₁ + r₁ ≤ q₂ * r₂ := by linarith
      omega
    have hA : (q₁ : ℝ) - (q₂ : ℝ) < 0 := by
      have : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hqq
      linarith
    have hB : 0 < (r₁ : ℝ) - (r₂ : ℝ) := by
      have : (r₂ : ℝ) < (r₁ : ℝ) := by exact_mod_cast hrr
      linarith
    exact mul_neg_of_neg_of_pos hA hB
  · have hq2_le : q₂ ≤ q₁ := Nat.le_of_not_lt hqq
    have hq2_lt : q₂ < q₁ := by
      by_contra hge
      have heq : q₁ = q₂ := by omega
      subst heq
      have hrl : r₁ < r₂ := by
        by_contra hle
        have : q₁ * r₂ ≤ q₁ * r₁ := Nat.mul_le_mul_left q₁ (Nat.le_of_not_lt hle)
        omega
      have hmul : q₁ * (r₁ + 1) ≤ q₁ * r₂ := Nat.mul_le_mul_left q₁ hrl
      have : q₁ * r₁ + q₁ ≤ q₁ * r₂ := by linarith
      omega
    have hrr : r₁ < r₂ := by
      by_contra hge
      have : q₂ * r₂ ≤ q₁ * r₁ := Nat.mul_le_mul (le_of_lt hq2_lt) (Nat.le_of_not_lt hge)
      omega
    have hA : 0 < (q₁ : ℝ) - (q₂ : ℝ) := by
      have : (q₂ : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq2_lt
      linarith
    have hB : (r₁ : ℝ) - (r₂ : ℝ) < 0 := by
      have : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hrr
      linarith
    exact mul_neg_of_pos_of_neg hA hB

/-- **Teorema da interseção obrigatória na faixa `|y*| ≤ 1` dentro do disco de Beltrami–Klein:**
toda colisão cruzada (`q₁·r₁ = n - 1`, `q₂·r₂ = n + 1`, `6 ∣ n`, `2 ≤ qᵢ ≤ rᵢ`) se cruza em um
ponto explícito `(x*, y*)` com `y* = 1 / (δ₁ - δ₂)`, `|y*| ≤ 1`, estritamente dentro da parábola
`(y*)² < x*` e estritamente dentro do disco unitário de Beltrami–Klein `‖Φ(x*, y*)‖² < 1`. -/
theorem colisao_cruzada_intersecao_faixa {n q₁ r₁ q₂ r₂ : ℕ}
    (hn : 1 ≤ n) (h6 : 6 ∣ n)
    (hq1_2 : 2 ≤ q₁) (hq1 : q₁ ≤ r₁) (hqr1 : q₁ * r₁ = n - 1)
    (hq2 : q₂ ≤ r₂) (hqr2 : q₂ * r₂ = n + 1) :
    let δ₁ := (poloAtras (q₁ : ℝ) (r₁ : ℝ)).2
    let δ₂ := (poloAtras (q₂ : ℝ) (r₂ : ℝ)).2
    let yStar := 1 / (δ₁ - δ₂)
    let xStar := (n : ℝ) + (δ₁ + δ₂) / (δ₁ - δ₂)
    cordaX (q₁ : ℝ) (r₁ : ℝ) yStar = xStar ∧
    cordaX (q₂ : ℝ) (r₂ : ℝ) yStar = xStar ∧
    |yStar| ≤ 1 ∧
    yStar ^ 2 < xStar ∧
    (phiCirculo xStar yStar).1 ^ 2 + (phiCirculo xStar yStar).2 ^ 2 < 1 := by
  have ⟨hne, habs⟩ := colisao_cruzada_nao_paralela hn h6 hq1 hqr1 hq2 hqr2
  have hsub_ne : (poloAtras (q₁ : ℝ) (r₁ : ℝ)).2 - (poloAtras (q₂ : ℝ) (r₂ : ℝ)).2 ≠ 0 :=
    sub_ne_zero.mpr hne
  have hqr1R : (q₁ : ℝ) * (r₁ : ℝ) = (n : ℝ) - 1 := by
    have : ((q₁ * r₁ : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hqr1
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at this
    exact this
  have hqr2R : (q₂ : ℝ) * (r₂ : ℝ) = (n : ℝ) + 1 := by
    have : ((q₂ * r₂ : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hqr2
    push_cast at this
    exact this
  have hq1_ge5 : 5 ≤ q₁ := by
    have hmod : (q₁ * r₁) % 6 = 5 := by
      have : n % 6 = 0 := Nat.mod_eq_zero_of_dvd h6
      omega
    have h2 : q₁ % 2 ≠ 0 := by
      intro h; have : (q₁ * r₁) % 2 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    have h3 : q₁ % 3 ≠ 0 := by
      intro h; have : (q₁ * r₁) % 3 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    omega
  have hr1_ge5 : 5 ≤ r₁ := le_trans hq1_ge5 hq1
  intro δ₁ δ₂ yStar xStar
  have hsub_ne' : δ₁ - δ₂ ≠ 0 := hsub_ne
  have hc1 : cordaX (q₁ : ℝ) (r₁ : ℝ) yStar = xStar := by
    change cordaX (q₁ : ℝ) (r₁ : ℝ) (1 / (δ₁ - δ₂)) = (n : ℝ) + (δ₁ + δ₂) / (δ₁ - δ₂)
    have hδ1 : (r₁ : ℝ) - (q₁ : ℝ) = 2 * δ₁ := by
      change (r₁ : ℝ) - (q₁ : ℝ) = 2 * (((r₁ : ℝ) - (q₁ : ℝ)) / 2); ring
    have hcord : cordaX (q₁ : ℝ) (r₁ : ℝ) (1 / (δ₁ - δ₂)) =
        (q₁ : ℝ) * (r₁ : ℝ) + ((r₁ : ℝ) - (q₁ : ℝ)) * (1 / (δ₁ - δ₂)) := by
      unfold cordaX; ring
    rw [hcord, hqr1R, hδ1]
    field_simp [hsub_ne']
    ring
  have hc2 : cordaX (q₂ : ℝ) (r₂ : ℝ) yStar = xStar := by
    change cordaX (q₂ : ℝ) (r₂ : ℝ) (1 / (δ₁ - δ₂)) = (n : ℝ) + (δ₁ + δ₂) / (δ₁ - δ₂)
    have hδ2 : (r₂ : ℝ) - (q₂ : ℝ) = 2 * δ₂ := by
      change (r₂ : ℝ) - (q₂ : ℝ) = 2 * (((r₂ : ℝ) - (q₂ : ℝ)) / 2); ring
    have hcord : cordaX (q₂ : ℝ) (r₂ : ℝ) (1 / (δ₁ - δ₂)) =
        (q₂ : ℝ) * (r₂ : ℝ) + ((r₂ : ℝ) - (q₂ : ℝ)) * (1 / (δ₁ - δ₂)) := by
      unfold cordaX; ring
    rw [hcord, hqr2R, hδ2]
    field_simp [hsub_ne']
    ring
  have hy_le : |yStar| ≤ 1 := by
    change |1 / (δ₁ - δ₂)| ≤ 1
    rw [abs_div, abs_one]
    exact div_le_one_of_le₀ habs (by linarith)
  have hy_bounds : -1 ≤ yStar ∧ yStar ≤ 1 := abs_le.mp hy_le
  have hlt_par : yStar ^ 2 < xStar := by
    have hsub := cordaX_sub_sq (q₁ : ℝ) (r₁ : ℝ) yStar
    rw [hc1] at hsub
    have hq1R : (5 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1_ge5
    have hr1R : (5 : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr1_ge5
    nlinarith
  have hx_gt : -1 < xStar := by nlinarith [sq_nonneg yStar]
  exact ⟨hc1, hc2, hy_le, hlt_par, phiCirculo_interior_zona_morte hlt_par hx_gt⟩

/-! ## 8. Medidas de Bertrand e cancelamento exato de Crofton hiperbólico em Beltrami–Klein -/

/-- **Geometria de Bertrand no círculo unitário:** para a corda ligando `A = Φ(q², -q)` a
`B = Φ(r², +r)` (`q·r > 1`), provamos exatamente:
1. comprimento ao quadrado `L² = 4(q + r)² / ((q² + 1)(r² + 1))`;
2. produto vetorial `(A × B)² = 4(qr - 1)²(q + r)² / ((q² + 1)²(r² + 1)²)`, dando distância
   euclidiana ao centro `p² = (qr - 1)² / ((q² + 1)(r² + 1))`;
3. dualidade radial exata com o polo exterior: `‖Φ(Q(q, r))‖² · p² = 1`. -/
theorem corda_bertrand_p_e_L {q r : ℝ} (hqr : 1 < q * r) :
    let A := phiCirculo (q ^ 2) (-q)
    let B := phiCirculo (r ^ 2) r
    let pSq := (q * r - 1) ^ 2 / ((q ^ 2 + 1) * (r ^ 2 + 1))
    let LSq := 4 * (q + r) ^ 2 / ((q ^ 2 + 1) * (r ^ 2 + 1))
    (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 = LSq ∧
    (A.1 * B.2 - A.2 * B.1) ^ 2 = pSq * LSq ∧
    ((phiCirculo (poloAtras q r).1 (poloAtras q r).2).1 ^ 2 +
     (phiCirculo (poloAtras q r).1 (poloAtras q r).2).2 ^ 2) * pSq = 1 := by
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hr1 : r ^ 2 + 1 ≠ 0 := by positivity
  have hqr1 : -(q * r) + 1 ≠ 0 := by linarith
  have hqr2 : q * r - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [phiCirculo]
    field_simp [hq1, hr1]
    ring
  · dsimp only [phiCirculo]
    field_simp [hq1, hr1]
    ring
  · dsimp only [phiCirculo, poloAtras]
    field_simp [hq1, hr1, hqr1, hqr2]
    ring

/-- **Cancelamento exato da medida de Crofton hiperbólica (`PSL₂(ℝ)` no disco de Klein):**
a densidade de Liouville `dθ₁ dθ₂ / (4 sin²((θ₂ - θ₁)/2))` cancela exatamente `(q² + 1)(r² + 1)`
e vira `dq dr / (q + r)²`; na mudança de variáveis `(n, t) = (q·r, r/q)`, seu jacobiano fatora em
`(dn / (2n)) · (dt / (t + 1)²)`, recuperando exatamente `d(distKlein n) = dn / (2n)`. -/
theorem crofton_hiperbolico_cancelamento {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    let J1 := (2 / (q ^ 2 + 1)) * (2 / (r ^ 2 + 1))
    let sin2 := (q + r) ^ 2 / ((q ^ 2 + 1) * (r ^ 2 + 1))
    let t := r / q
    J1 / (4 * sin2) = 1 / (q + r) ^ 2 ∧
    (1 / (q + r) ^ 2) * (1 / (2 * t)) = (1 / (2 * (q * r))) * (1 / (t + 1) ^ 2) := by
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hr1 : r ^ 2 + 1 ≠ 0 := by positivity
  have hqr : q + r ≠ 0 := by linarith
  have hqne : q ≠ 0 := hq.ne'
  have hrne : r ≠ 0 := hr.ne'
  have ht1 : r / q + 1 ≠ 0 := by positivity
  intro J1 sin2 t
  refine ⟨?_, ?_⟩
  · change ((2 / (q ^ 2 + 1)) * (2 / (r ^ 2 + 1))) /
      (4 * ((q + r) ^ 2 / ((q ^ 2 + 1) * (r ^ 2 + 1)))) = 1 / (q + r) ^ 2
    field_simp [hq1, hr1, hqr]
    ring
  · change (1 / (q + r) ^ 2) * (1 / (2 * (r / q))) = (1 / (2 * (q * r))) * (1 / (r / q + 1) ^ 2)
    field_simp [hqr, hqne, hrne, ht1]
    ring

#print axioms corda_parabola_intersecao_eixo
#print axioms gemeos_iff_sem_corda_dupla
#print axioms poloSuperior_tangentes_e_exterior
#print axioms poloAtras_tangentes_e_exterior
#print axioms polar_poloAtras_eq_corda
#print axioms identidade_hiperbolica_polos
#print axioms polo_lado_esquerdo_mod3
#print axioms polo_lado_direito_mod3
#print axioms phiCirculo_forma_quadratica
#print axioms phiCirculo_parabola_no_circulo
#print axioms phiCirculo_interior_zona_morte
#print axioms phiCirculo_poloAtras_alem_infinito
#print axioms metrica_klein_eq_meio_log
#print axioms metrica_klein_mul
#print axioms zona_blindada_esquerda_parabola
#print axioms hCorda_eq_zero_iff_prime
#print axioms identidade_lado_unico
#print axioms decomposicao_colisoes_acopladas
#print axioms reducao_colisao_cruzada
#print axioms gemeos_reducao_colisao_cruzada
#print axioms cordaX_sub_sq
#print axioms colisao_cruzada_nao_paralela
#print axioms colisao_cruzada_intercala
#print axioms colisao_cruzada_intersecao_faixa
#print axioms corda_bertrand_p_e_L
#print axioms crofton_hiperbolico_cancelamento

end GeometriaConicaParabola
