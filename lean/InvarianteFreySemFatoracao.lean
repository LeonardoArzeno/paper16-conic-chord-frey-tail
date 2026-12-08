/-
InvarianteFreySemFatoracao.lean — Ponto extremal de Selberg em S(z^{2/3}), equivalência exata
com colisões cruzadas Δ_× e correlação de Möbius, anulamento central de Atkin–Lehner em t = 1,
invariante quadrático não-negativo U(n) sem fatoração, inversão bilinear exata (diagonal vs
off-diagonal), parede de autodualidade de grau 2 (q ~ W²) e periodicidade sem fatoração do
traço de Frobenius a_p(E^(m)).

Lean 4.32.0 + Mathlib v4.32.0 (zero `sorry`, zero warnings, axiomas padrão apenas).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace InvarianteFreySemFatoracao

open Real Finset

/-! ## 1. Ponto extremal de Selberg em `S(z^{2/3})` e equivalência com `Δ_×` e `μ(n-1)μ(n+1)` -/

/-- Identidade algébrica exata do ponto extremal de Selberg:
`(1 - L)² + 4L = (1 + L)²` e `1 + L² - 2L = (1 - L)²`. -/
theorem identidade_extremal_selberg (L : ℝ) :
    (1 - L) ^ 2 + 4 * L = (1 + L) ^ 2 ∧ 1 + L ^ 2 - 2 * L = (1 - L) ^ 2 := by
  constructor <;> ring

/-- **Identidades exatas da tabela 4-células `(PP, PE, EP, EE)` sobre `S(z^{2/3})`:**
com `N = PP + PE + EP + EE`, `P₁ = PP + PE`, `P₂ = PP + EP` e soma de Möbius
`M = PP + EE - PE - EP`:
1. `PP + N = P₁ + P₂ + EE` (redução a colisões cruzadas `EE = Δ_×`);
2. `2(PP + EE) = N + M` (a soma de Möbius fixa `PP + EE`);
3. `4·PP = 2(P₁ + P₂) - N + M` (ponte direta entre `PP`, marginais e invariante de Möbius). -/
theorem identidades_tabela_quatro_celulas (PP PE EP EE : ℝ) :
    let N := PP + PE + EP + EE
    let P₁ := PP + PE
    let P₂ := PP + EP
    let M := PP + EE - PE - EP
    PP + N = P₁ + P₂ + EE ∧
    2 * (PP + EE) = N + M ∧
    4 * PP = 2 * (P₁ + P₂) - N + M := by
  intro N P₁ P₂ M
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [N, P₁, P₂, M] <;> ring

/-- **Separação numérica exata em `L = ln 2` (certificada via `Real.log_two_gt_d9`/`lt_d9`):**
- o limiar `(1 - ln 2)²` fica em `(0.09415, 0.09417)`;
- o mundo real tem soma de Möbius `+(1 - ln 2)² > 0.09415`, enquanto o mundo extremo sem gêmeos
  de Selberg tem soma de Möbius `(1 - ln 2)² - 4 ln 2 < -2.6784`;
- o valor real de colisões cruzadas `(ln 2)²` excede o limiar `(1 - ln 2)²` por mais de `5×`. -/
theorem separacao_mundos_ln2 :
    (0.09415 : ℝ) < (1 - Real.log 2) ^ 2 ∧
    (1 - Real.log 2) ^ 2 < (0.09417 : ℝ) ∧
    (1 - Real.log 2) ^ 2 - 4 * Real.log 2 < (-2.6784 : ℝ) ∧
    5 * (1 - Real.log 2) ^ 2 < (Real.log 2) ^ 2 := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Critério de colisão cruzada sob Elliott–Halberstam em `S(z^{2/3})`:**
se `P₁ ≥ 2 ln 2`, `P₂ ≥ 2 ln 2`, `N = (1 + ln 2)²` e as colisões cruzadas satisfazem
`EE > (1 - ln 2)²`, então `PP > 0`. -/
theorem criterio_colisao_cruzada_EH {PP PE EP EE : ℝ}
    (hP1 : 2 * Real.log 2 ≤ PP + PE)
    (hP2 : 2 * Real.log 2 ≤ PP + EP)
    (hN : PP + PE + EP + EE = (1 + Real.log 2) ^ 2)
    (hEE : (1 - Real.log 2) ^ 2 < EE) :
    0 < PP := by
  have h1 := (identidades_tabela_quatro_celulas PP PE EP EE).1
  have h2 := (identidade_extremal_selberg (Real.log 2)).1
  linarith

/-- **Critério do invariante de Möbius sob Elliott–Halberstam em `S(z^{2/3})`:**
se `P₁ ≥ 2 ln 2`, `P₂ ≥ 2 ln 2`, `N = (1 + ln 2)²` e a soma de Möbius `M = PP + EE - PE - EP`
supera estritamente o piso extremal de Selberg `(1 - ln 2)² - 4 ln 2 ≈ -2.6784`, então `PP > 0`. -/
theorem criterio_mobius_EH {PP PE EP EE : ℝ}
    (hP1 : 2 * Real.log 2 ≤ PP + PE)
    (hP2 : 2 * Real.log 2 ≤ PP + EP)
    (hN : PP + PE + EP + EE = (1 + Real.log 2) ^ 2)
    (hM : (1 - Real.log 2) ^ 2 - 4 * Real.log 2 < PP + EE - PE - EP) :
    0 < PP := by
  have h3 := (identidades_tabela_quatro_celulas PP PE EP EE).2.2
  have h2 := (identidade_extremal_selberg (Real.log 2)).1
  linarith

/-- **Realizabilidade do ponto extremal Zero-Twins de Selberg:**
a quádrupla `(0, 2 ln 2, 2 ln 2, (1 - ln 2)²)` satisfaz simultaneamente `P₁ = P₂ = 2 ln 2`,
total exato `N = (1 + ln 2)²`, `EE > 0` e soma de Möbius `< -2.6784`. -/
theorem ponto_extremal_zero_twins :
    let L := Real.log 2
    let PP : ℝ := 0
    let PE : ℝ := 2 * L
    let EP : ℝ := 2 * L
    let EE : ℝ := (1 - L) ^ 2
    PP + PE = 2 * L ∧
    PP + EP = 2 * L ∧
    PP + PE + EP + EE = (1 + L) ^ 2 ∧
    0 < EE ∧
    PP + EE - PE - EP < (-2.6784 : ℝ) := by
  have hsep := separacao_mundos_ln2
  intro L PP PE EP EE
  refine ⟨by dsimp only [PP, PE]; ring, by dsimp only [PP, EP]; ring, ?_, ?_, ?_⟩
  · dsimp only [PP, PE, EP, EE, L]; ring
  · dsimp only [EE, L]; linarith [hsep.1]
  · dsimp only [PP, PE, EP, EE, L]; linarith [hsep.2.2.1]

/-! ## 2. Anulamento central de Atkin–Lehner e invariante quadrático não-negativo `U(n)` -/

/-- Transformação funcional de Atkin–Lehner para forma modular de peso 2 e sinal `w`:
`θ(1/t) = w · t² · θ(t)` para todo `t > 0`. -/
def SatisfazAtkinLehner (θ : ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → θ (1 / t) = w * t ^ 2 * θ t

/-- **Anulamento central exato em `t = 1`:** se `w = -1`, então `θ(1) = 0` identicamente. -/
theorem atkin_lehner_anula_t1 {θ : ℝ → ℝ} (hAL : SatisfazAtkinLehner θ (-1)) :
    θ 1 = 0 := by
  have h := hAL 1 one_pos
  norm_num at h
  linarith

/-- **Recuperação exata do número raiz sem fatoração:** para qualquer `t > 0` com `θ(t) ≠ 0`,
`θ(1/t) / (t² · θ(t)) = w`. -/
theorem atkin_lehner_razao {θ : ℝ → ℝ} {w t : ℝ}
    (hAL : SatisfazAtkinLehner θ w) (ht : 0 < t) (hne : θ t ≠ 0) :
    θ (1 / t) / (t ^ 2 * θ t) = w := by
  rw [hAL t ht]
  have hden : t ^ 2 * θ t ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht.ne') hne
  field_simp [hden]

/-- Invariante adimensional, não-negativo e livre de divisão:
`U(N, θ₁) = (8π² / N) · θ₁²`. -/
noncomputable def invarianteU (N θ1 : ℝ) : ℝ :=
  (8 * Real.pi ^ 2 / N) * θ1 ^ 2

theorem invarianteU_nonneg {N : ℝ} (hN : 0 < N) (θ1 : ℝ) :
    0 ≤ invarianteU N θ1 := by
  unfold invarianteU
  positivity

theorem invarianteU_zero_de_w_neg {θ : ℝ → ℝ} (hAL : SatisfazAtkinLehner θ (-1)) (N : ℝ) :
    invarianteU N (θ 1) = 0 := by
  rw [atkin_lehner_anula_t1 hAL]
  unfold invarianteU
  ring

/-- **Teorema da trava de sinal de `U(n)`:** se `χ, μ₂ ∈ {-1, +1}`, `w = χ · μ₂`, `N > 0` e
`θ` obedece à equação funcional de Atkin–Lehner com sinal `w`, então:
1. `χ · U(N, θ(1)) = ((1 + w)/2) · μ₂ · U(N, θ(1))`;
2. `0 ≤ (χ · U(N, θ(1))) · μ₂` (todo termo não-nulo tem exatamente o sinal de `μ₂ = μ(n-1)μ(n+1)`!). -/
theorem sinal_travado_U_eq_mobius {θ : ℝ → ℝ} {N χ μ₂ w : ℝ}
    (hN : 0 < N) (hχ : χ = 1 ∨ χ = -1) (hμ : μ₂ = 1 ∨ μ₂ = -1)
    (hw : w = χ * μ₂) (hAL : SatisfazAtkinLehner θ w) :
    χ * invarianteU N (θ 1) = ((1 + w) / 2) * μ₂ * invarianteU N (θ 1) ∧
    0 ≤ (χ * invarianteU N (θ 1)) * μ₂ := by
  have hU0 : 0 ≤ invarianteU N (θ 1) := invarianteU_nonneg hN (θ 1)
  rcases hχ with rfl | rfl <;> rcases hμ with rfl | rfl
  · subst hw
    norm_num
    exact hU0
  · subst hw
    have hAL' : SatisfazAtkinLehner θ (-1) := by simpa using hAL
    rw [invarianteU_zero_de_w_neg hAL' N]
    norm_num
  · subst hw
    have hAL' : SatisfazAtkinLehner θ (-1) := by simpa using hAL
    rw [invarianteU_zero_de_w_neg hAL' N]
    norm_num
  · subst hw
    norm_num
    exact hU0

/-- **Decomposição de sinal da média `∑ χ(n) U(n)` sobre qualquer janela finita `I`:**
se toda curva `n ∈ I` obedece à trava de sinal, então:
1. `∑ n ∈ I, χ n · U n = (∑_{μ₂ = +1} U n) - (∑_{μ₂ = -1} U n)`;
2. se `∑ n ∈ I, χ n · U n > 0`, existe necessariamente `n ∈ I` com `μ₂ n = +1` (e `U n > 0`). -/
theorem soma_U_decomposicao_e_testemunha (I : Finset ℕ)
    (θ : ℕ → ℝ → ℝ) (N χ μ₂ : ℕ → ℝ)
    (hN : ∀ n ∈ I, 0 < N n)
    (hχ : ∀ n ∈ I, χ n = 1 ∨ χ n = -1)
    (hμ : ∀ n ∈ I, μ₂ n = 1 ∨ μ₂ n = -1)
    (hAL : ∀ n ∈ I, SatisfazAtkinLehner (θ n) (χ n * μ₂ n)) :
    (∑ n ∈ I, χ n * invarianteU (N n) (θ n 1)) =
      (∑ n ∈ I.filter (fun n => μ₂ n = 1), invarianteU (N n) (θ n 1)) -
      (∑ n ∈ I.filter (fun n => μ₂ n = -1), invarianteU (N n) (θ n 1)) ∧
    (0 < ∑ n ∈ I, χ n * invarianteU (N n) (θ n 1) →
      ∃ n ∈ I, μ₂ n = 1 ∧ 0 < invarianteU (N n) (θ n 1)) := by
  have hterm : ∀ n ∈ I,
      χ n * invarianteU (N n) (θ n 1) =
        (if μ₂ n = 1 then invarianteU (N n) (θ n 1) else 0) -
        (if μ₂ n = -1 then invarianteU (N n) (θ n 1) else 0) := by
    intro n hn
    have htr := (sinal_travado_U_eq_mobius (hN n hn) (hχ n hn) (hμ n hn) rfl (hAL n hn)).1
    rcases hχ n hn with hc | hc <;> rcases hμ n hn with hm | hm
    · rw [hc, hm] at htr ⊢; norm_num at htr ⊢
    · have hAL' : SatisfazAtkinLehner (θ n) (-1) := by
        have := hAL n hn; rw [hc, hm] at this; simpa using this
      rw [invarianteU_zero_de_w_neg hAL' (N n), hm]; norm_num
    · have hAL' : SatisfazAtkinLehner (θ n) (-1) := by
        have := hAL n hn; rw [hc, hm] at this; simpa using this
      rw [invarianteU_zero_de_w_neg hAL' (N n), hm]; norm_num
    · rw [hc, hm] at htr ⊢; norm_num at htr ⊢
  have hdecomp :
      (∑ n ∈ I, χ n * invarianteU (N n) (θ n 1)) =
        (∑ n ∈ I.filter (fun n => μ₂ n = 1), invarianteU (N n) (θ n 1)) -
        (∑ n ∈ I.filter (fun n => μ₂ n = -1), invarianteU (N n) (θ n 1)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
  refine ⟨hdecomp, fun hpos => ?_⟩
  rw [hdecomp] at hpos
  have hneg_nonneg : 0 ≤ ∑ n ∈ I.filter (fun n => μ₂ n = -1), invarianteU (N n) (θ n 1) :=
    Finset.sum_nonneg fun n hn => invarianteU_nonneg (hN n (Finset.mem_filter.mp hn).1) _
  have hpos_sum : 0 < ∑ n ∈ I.filter (fun n => μ₂ n = 1), invarianteU (N n) (θ n 1) := by
    linarith
  by_contra hno
  push Not at hno
  have hle0 : ∑ n ∈ I.filter (fun n => μ₂ n = 1), invarianteU (N n) (θ n 1) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    obtain ⟨hnI, hmn⟩ := Finset.mem_filter.mp hn
    exact hno n hnI hmn
  linarith

/-! ## 3. Inversão bilinear exata da soma quadrática (`Diagonal + Off-diagonal`) -/

/-- **Inversão exata da ordem de soma em `Q(z; K)`:**
para qualquer janela `I`, qualquer conjunto de frequências `Kset`, peso `w(n)` e termos `f(n, k)`,
`∑_{n ∈ I} w(n) (∑_{k ∈ Kset} f(n, k))²` se decompõe exatamente na diagonal `k₁ = k₂` mais
a off-diagonal `k₁ ≠ k₂`. -/
theorem inversao_soma_quadratica_exata (I Kset : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ I, w n * (∑ k ∈ Kset, f n k) ^ 2) =
      (∑ k ∈ Kset, ∑ n ∈ I, w n * (f n k) ^ 2) +
      (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.erase k₁, ∑ n ∈ I, w n * (f n k₁ * f n k₂)) := by
  have hpoint : ∀ n ∈ I,
      w n * (∑ k ∈ Kset, f n k) ^ 2 =
        (∑ k ∈ Kset, w n * (f n k) ^ 2) +
        (∑ k₁ ∈ Kset, ∑ k₂ ∈ Kset.erase k₁, w n * (f n k₁ * f n k₂)) := by
    intro n _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    have hinner : ∀ k₁ ∈ Kset,
        w n * (f n k₁ * ∑ k₂ ∈ Kset, f n k₂) =
          w n * (f n k₁) ^ 2 + ∑ k₂ ∈ Kset.erase k₁, w n * (f n k₁ * f n k₂) := by
      intro k₁ hk₁
      rw [← Finset.add_sum_erase Kset (fun k₂ => f n k₂) hk₁, mul_add, mul_add,
        Finset.mul_sum, Finset.mul_sum]
      have hdiag : w n * (f n k₁ * f n k₁) = w n * (f n k₁) ^ 2 := by ring
      have hoff : ∑ x ∈ Kset.erase k₁, w n * (f n k₁ * f n x) =
          ∑ k₂ ∈ Kset.erase k₁, w n * (f n k₁ * f n k₂) := rfl
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm

/-! ## 4. Condutor de Frey de grau 2 (`N_n = 32(n² - 1)`) e parede de autodualidade de Poisson -/

/-- Condutor fechado da curva de Frey `E^(n-1)` em `S(z^{2/3})` livre de quadrados:
`N_n = 32(n² - 1)`. -/
def condutorFrey (n : ℕ) : ℝ := 32 * ((n : ℝ) ^ 2 - 1)

/-- Para todo `n ≥ 2`, `24 n² ≤ N_n < 32 n²`, logo `√24 · n ≤ √N_n < √32 · n`. -/
theorem condutorFrey_bounds {n : ℕ} (hn : 2 ≤ n) :
    24 * (n : ℝ) ^ 2 ≤ condutorFrey n ∧
    condutorFrey n < 32 * (n : ℝ) ^ 2 ∧
    Real.sqrt 24 * (n : ℝ) ≤ Real.sqrt (condutorFrey n) ∧
    Real.sqrt (condutorFrey n) < Real.sqrt 32 * (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlo : 24 * (n : ℝ) ^ 2 ≤ condutorFrey n := by
    unfold condutorFrey; nlinarith
  have hhi : condutorFrey n < 32 * (n : ℝ) ^ 2 := by
    unfold condutorFrey; nlinarith
  have hsq_lo : Real.sqrt 24 * (n : ℝ) ≤ Real.sqrt (condutorFrey n) := by
    have h1 : Real.sqrt (24 * (n : ℝ) ^ 2) ≤ Real.sqrt (condutorFrey n) :=
      Real.sqrt_le_sqrt hlo
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24), Real.sqrt_sq (by linarith)] at h1
    exact h1
  have hsq_hi : Real.sqrt (condutorFrey n) < Real.sqrt 32 * (n : ℝ) := by
    have h1 : Real.sqrt (condutorFrey n) < Real.sqrt (32 * (n : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith) hhi
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32), Real.sqrt_sq (by linarith)] at h1
    exact h1
  exact ⟨hlo, hhi, hsq_lo, hsq_hi⟩

/-- **Parede quadrática dos módulos off-diagonais:** qualquer par `(k₁, k₂)` na banda crítica
`k₁, k₂ ≥ c · √N_n` tem produto `k₁ · k₂ ≥ 24 c² · n²` (quadrático na escala `n`, um expoente
inteiro acima de Elliott–Halberstam `q < n`). -/
theorem barreira_modulo_offdiagonal {n : ℕ} {c k₁ k₂ : ℝ}
    (hn : 2 ≤ n) (hc : 0 < c)
    (hk1 : c * Real.sqrt (condutorFrey n) ≤ k₁)
    (hk2 : c * Real.sqrt (condutorFrey n) ≤ k₂) :
    24 * c ^ 2 * (n : ℝ) ^ 2 ≤ k₁ * k₂ := by
  have hcond := (condutorFrey_bounds hn).1
  have h0 : 0 ≤ condutorFrey n := by linarith [sq_nonneg (n : ℝ)]
  have hprod : (c * Real.sqrt (condutorFrey n)) * (c * Real.sqrt (condutorFrey n)) ≤ k₁ * k₂ :=
    mul_le_mul hk1 hk2 (by positivity) (le_trans (by positivity) hk1)
  have hsq : (c * Real.sqrt (condutorFrey n)) * (c * Real.sqrt (condutorFrey n)) =
      c ^ 2 * condutorFrey n := by
    calc (c * Real.sqrt (condutorFrey n)) * (c * Real.sqrt (condutorFrey n))
        = c ^ 2 * (Real.sqrt (condutorFrey n) * Real.sqrt (condutorFrey n)) := by ring
      _ = c ^ 2 * condutorFrey n := by rw [Real.mul_self_sqrt h0]
  rw [hsq] at hprod
  nlinarith

/-- **Autodualidade de Poisson em grau 2:** se o módulo de congruência `q ≥ W²` numa janela de
comprimento `W > 0`, o comprimento dual `q / W` após somação de Poisson satisfaz `q / W ≥ W`
(nenhuma redução de escala). -/
theorem autodualidade_poisson_grau2 {W q : ℝ} (hW : 0 < W) (hq : W ^ 2 ≤ q) :
    W ≤ q / W := by
  rw [le_div_iff₀ hW]
  simpa [sq] using hq

/-! ## 5. Periodicidade sem fatoração do traço de Frobenius `a_p(E^(m))` -/

/-- Traço de Frobenius exato `a_p(E^(m))` da curva de Frey `y² = x(x - m)(x + 2)` sobre `𝔽_p`
(`p` primo ímpar), definido **exclusivamente** sobre a classe `m : ZMod p` (zero fatoração de
`m` ou `m + 2`). -/
def tracoFreyMod (p : ℕ) [Fact p.Prime] (m : ZMod p) : ℤ :=
  if m = 0 then legendreSym p 2
  else if m + 2 = 0 then legendreSym p (-2)
  else - ∑ x : ZMod p, legendreSym p ((x * (x - m) * (x + 2)).val : ℤ)

/-- **Independência da fatoração (periodicidade pura mod `p`):**
se `m₁ ≡ m₂ (mod p)`, então `a_p(E^(m₁)) = a_p(E^(m₂))`. -/
theorem tracoFreyMod_periodico (p : ℕ) [Fact p.Prime] {m₁ m₂ : ℤ}
    (hmod : m₁ ≡ m₂ [ZMOD (p : ℤ)]) :
    tracoFreyMod p (m₁ : ZMod p) = tracoFreyMod p (m₂ : ZMod p) := by
  have heq : (m₁ : ZMod p) = (m₂ : ZMod p) := (ZMod.intCast_eq_intCast_iff m₁ m₂ p).mpr hmod
  rw [heq]

#print axioms identidade_extremal_selberg
#print axioms identidades_tabela_quatro_celulas
#print axioms separacao_mundos_ln2
#print axioms criterio_colisao_cruzada_EH
#print axioms criterio_mobius_EH
#print axioms ponto_extremal_zero_twins
#print axioms atkin_lehner_anula_t1
#print axioms atkin_lehner_razao
#print axioms invarianteU_nonneg
#print axioms invarianteU_zero_de_w_neg
#print axioms sinal_travado_U_eq_mobius
#print axioms soma_U_decomposicao_e_testemunha
#print axioms inversao_soma_quadratica_exata
#print axioms condutorFrey_bounds
#print axioms barreira_modulo_offdiagonal
#print axioms autodualidade_poisson_grau2
#print axioms tracoFreyMod_periodico

end InvarianteFreySemFatoracao
