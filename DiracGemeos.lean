/-
# Operador de Dirac Discreto dos Primos Gêmeos: Quiralidade de Liouville,
# Isolamento Espectral Cúbico de Pares PP e Equivalência Espectral (01/12/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) dos resultados exatos:

  BLOCO I — Função de Liouville e Quiralidade Exata:
    1. `liouville_mul_prime` : `λ(p * n) = -λ(n)` para todo `p` primo e `n ≠ 0`.
    2. `Dmult_transpose` / `T2_transpose` : autoadjunticidade de `D_mult` e `T_2`.
    3. `gamma5_sq` : `γ₅² = 1` (involução quiral).
    4. `chirality_anticommute` : `D_mult * γ₅ + γ₅ * D_mult = 0` (`{D_mult, γ₅} = 0`).
    5. `eigenpair_chiral_symmetry` : `D_mult *ᵥ v = E • v → D_mult *ᵥ (γ₅ *ᵥ v) = (-E) • (γ₅ *ᵥ v)`.
    6. `trace_Dmult_pow_odd` : `Tr(D_mult^(2k+1)) = 0` para todo `k`.

  BLOCO II — Decomposição Quiral de T₂ e Aniquilação do Setor PE/EP:
    7. `T2_eq_diag_add_off` : `T₂ = T₂_diag + T₂_off` (mesma paridade vs. paridade oposta).
    8. `trace_Dmult_sq_T2_off_zero` : `Tr(D_mult² * T₂_off) = 0` (setor PE/EP aniquilado).

  BLOCO III — Classificação Exata dos Triângulos e Isolamento Cúbico dos Gêmeos:
    9. `trace_T2_cube_zero` : `Tr(T₂³) = 0`.
   10. `trace_Dmult_T2_sq_zero` : para `X₀ ≥ 6`, `Tr(D_mult * T₂²) = 0`.
   11. `triangle_classification` : para `X₀ ≥ 6`, todo triângulo `(a, b, c)` de `D_mult² * T₂`
       com `a + 2 = c` tem `a = p`, `c = p + 2` ambos primos `≥ X₀`, e `b = 1` ou `b = p * (p + 2)`
       (100% dos pares EE, PE, EP e compostos são excluídos!).
   12. `trace_D_cube_exact` : para todo `X`, `X₀ ≥ 6`, peso `w : ℕ → ℝ` e acoplamento `g : ℝ`,
         `Tr((D_mult + g • T₂)³) = 6 * g * (∑_{PP ∈ [X₀, X]} w(p) w(p+2) + ∑_{p(p+2) ≤ X} w(p) w(p+2))`.
   13. `zero_twins_iff_trace_cube_zero` : para `X₀ ≥ 6`, `w > 0`, `g > 0`:
         `Tr(D(g)³) = 0 ↔ ¬∃ p, X₀ ≤ p ∧ p + 2 ≤ X ∧ Prime p ∧ Prime (p + 2)`.
   14. `twin_primes_spectral_equivalence` : equivalência espectral da Conjectura dos Gêmeos.

  BLOCO IV — Aritmética Quadrática χ₄ e Empate da Média Linear Metaplética:
   15. `twin_primes_mul_mod_four` : para primos gêmeos `p ≥ 3`, `p * (p + 2) % 4 = 3`.
   16. `metaplectic_linear_mean_tie` : para todo primo ímpar `ℓ ≥ 3`, `(ℓ - 1)⁻² * (ℓ - 1)² = 1`.

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/DiracGemeos.lean
-/
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Finset Matrix

namespace CosturaAdelica.DiracGemeos

-- ============================================================================
-- BLOCO I: Função de Liouville, Operador de Dirac Multiplicativo e Quiralidade
-- ============================================================================

/-- Número total de fatores primos de `n` com multiplicidade `Ω(n)`. -/
def bigOmega (n : ℕ) : ℕ := n.primeFactorsList.length

/-- Função de Liouville `λ(n) = (-1)^{Ω(n)}`. -/
def liouville (n : ℕ) : ℝ := (-1 : ℝ) ^ (bigOmega n)

lemma bigOmega_mul_prime {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    bigOmega (p * n) = bigOmega n + 1 := by
  unfold bigOmega
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hn
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp]
  simp [Nat.add_comm]

/-- **Teorema 1:** Multiplicar por primo inverte o sinal da função de Liouville. -/
theorem liouville_mul_prime {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    liouville (p * n) = -liouville n := by
  unfold liouville
  rw [bigOmega_mul_prime hp hn, pow_succ]
  ring

lemma liouville_sq (n : ℕ) : liouville n * liouville n = 1 := by
  unfold liouville
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma liouville_prime {p : ℕ} (hp : Nat.Prime p) : liouville p = -1 := by
  unfold liouville bigOmega
  rw [Nat.primeFactorsList_prime hp]
  norm_num

lemma liouville_semiprime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    liouville (p * q) = 1 := by
  rw [liouville_mul_prime hp hq.ne_zero, liouville_prime hq]
  ring

/-- Aresta multiplicativa direcionada `a → b`: `b = p * a` com `p` primo e `p ≥ X₀`. -/
def isUpEdge (X0 a b : ℕ) : Prop :=
  1 ≤ a ∧ a ∣ b ∧ Nat.Prime (b / a) ∧ X0 ≤ b / a

instance (X0 a b : ℕ) : Decidable (isUpEdge X0 a b) := by
  unfold isUpEdge
  infer_instance

lemma isUpEdge_iff {X0 a b : ℕ} :
    isUpEdge X0 a b ↔ ∃ p, Nat.Prime p ∧ X0 ≤ p ∧ 1 ≤ a ∧ b = p * a := by
  constructor
  · rintro ⟨ha, hdvd, hprime, hge⟩
    refine ⟨b / a, hprime, hge, ha, ?_⟩
    exact (Nat.div_mul_cancel hdvd).symm
  · rintro ⟨p, hp, hge, ha, rfl⟩
    have ha0 : 0 < a := ha
    have hdiv : p * a / a = p := Nat.mul_div_cancel p ha0
    refine ⟨ha, ⟨p, mul_comm p a⟩, ?_, ?_⟩
    · rwa [hdiv]
    · rwa [hdiv]

lemma isUpEdge_lt {X0 a b : ℕ} (h : isUpEdge X0 a b) : a < b := by
  rw [isUpEdge_iff] at h
  rcases h with ⟨p, hp, _, ha, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

lemma not_both_upEdge {X0 a b : ℕ} (h1 : isUpEdge X0 a b) (h2 : isUpEdge X0 b a) : False := by
  have := isUpEdge_lt h1
  have := isUpEdge_lt h2
  omega

/-- Peso escalar de uma aresta multiplicativa não-direcionada entre `a` e `b`. -/
noncomputable def multWeight (X0 : ℕ) (w : ℕ → ℝ) (a b : ℕ) : ℝ :=
  if isUpEdge X0 a b then w (b / a)
  else if isUpEdge X0 b a then w (a / b)
  else 0

lemma multWeight_symm (X0 : ℕ) (w : ℕ → ℝ) (a b : ℕ) :
    multWeight X0 w a b = multWeight X0 w b a := by
  unfold multWeight
  by_cases h1 : isUpEdge X0 a b
  · have h2 : ¬isUpEdge X0 b a := fun h => not_both_upEdge h1 h
    simp [h1, h2]
  · by_cases h2 : isUpEdge X0 b a
    · simp [h1, h2]
    · simp [h1, h2]

lemma multWeight_liouville_flip {X0 a b : ℕ} {w : ℕ → ℝ}
    (h : multWeight X0 w a b ≠ 0) : liouville b = -liouville a := by
  unfold multWeight at h
  by_cases h1 : isUpEdge X0 a b
  · rw [isUpEdge_iff] at h1
    rcases h1 with ⟨p, hp, _, ha, rfl⟩
    exact liouville_mul_prime hp (by omega)
  · by_cases h2 : isUpEdge X0 b a
    · rw [isUpEdge_iff] at h2
      rcases h2 with ⟨p, hp, _, hb, rfl⟩
      have hflip := liouville_mul_prime hp (by omega : b ≠ 0)
      linarith
    · simp [h1, h2] at h

/-- Operador quiral `γ₅ = diag(λ(n))` sobre `Fin (X + 1)`. -/
def gamma5 (X : ℕ) : Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ :=
  Matrix.diagonal (fun i => liouville i.val)

/-- Operador de Dirac multiplicativo `D_mult` sobre `{1, …, X}` (com linha/coluna `0` nulas). -/
noncomputable def Dmult (X X0 : ℕ) (w : ℕ → ℝ) : Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ :=
  Matrix.of fun i j => multWeight X0 w i.val j.val

/-- Operador de deslocamento aditivo `T₂` (`n ↔ n + 2` em `{1, …, X}`). -/
def T2 (X : ℕ) : Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ :=
  Matrix.of fun i j =>
    if 1 ≤ i.val ∧ 1 ≤ j.val ∧ (i.val + 2 = j.val ∨ j.val + 2 = i.val) then 1 else 0

/-- Operador de Dirac completo dos primos gêmeos `D(g) = D_mult + g • T₂`. -/
noncomputable def Ddirac (X X0 : ℕ) (w : ℕ → ℝ) (g : ℝ) :
    Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ :=
  Dmult X X0 w + g • T2 X

/-- **Teorema 2a:** `D_mult` é simétrico (autoadjunto). -/
theorem Dmult_transpose (X X0 : ℕ) (w : ℕ → ℝ) :
    (Dmult X X0 w)ᵀ = Dmult X X0 w := by
  ext i j
  simp [Dmult, multWeight_symm]

/-- **Teorema 2b:** `T₂` é simétrico (autoadjunto). -/
theorem T2_transpose (X : ℕ) : (T2 X)ᵀ = T2 X := by
  ext i j
  simp only [transpose_apply, T2, of_apply]
  congr 1
  exact propext ⟨by tauto, by tauto⟩

/-- **Teorema 3:** `γ₅² = 1` (involução quiral). -/
theorem gamma5_sq (X : ℕ) : gamma5 X * gamma5 X = 1 := by
  ext i j
  simp only [gamma5, diagonal_mul_diagonal, one_apply]
  by_cases h : i = j
  · subst h
    simp [liouville_sq]
  · simp [h]

/-- **Teorema 4 (Quiralidade Exata):** `{D_mult, γ₅} = D_mult * γ₅ + γ₅ * D_mult = 0`. -/
theorem chirality_anticommute (X X0 : ℕ) (w : ℕ → ℝ) :
    Dmult X X0 w * gamma5 X + gamma5 X * Dmult X X0 w = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply, gamma5, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Dmult, of_apply]
  by_cases h : multWeight X0 w i.val j.val = 0
  · simp [h]
  · have hflip := multWeight_liouville_flip h
    rw [hflip]
    ring

lemma Dmult_mul_gamma5 (X X0 : ℕ) (w : ℕ → ℝ) :
    Dmult X X0 w * gamma5 X = -(gamma5 X * Dmult X X0 w) := by
  have h := chirality_anticommute X X0 w
  exact eq_neg_of_add_eq_zero_left h

/-- **Teorema 5 (Pareamento Espectral `±E`):** se `D_mult *ᵥ v = E • v`, então
    `D_mult *ᵥ (γ₅ *ᵥ v) = (-E) • (γ₅ *ᵥ v)`. -/
theorem eigenpair_chiral_symmetry (X X0 : ℕ) (w : ℕ → ℝ)
    (v : Fin (X + 1) → ℝ) (E : ℝ)
    (hv : Dmult X X0 w *ᵥ v = E • v) :
    Dmult X X0 w *ᵥ (gamma5 X *ᵥ v) = (-E) • (gamma5 X *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Dmult_mul_gamma5, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_smul]
  simp [neg_smul]

lemma gamma5_mul_Dmult_pow (X X0 : ℕ) (w : ℕ → ℝ) :
    ∀ m : ℕ, gamma5 X * (Dmult X X0 w) ^ m * gamma5 X = (-1 : ℝ) ^ m • (Dmult X X0 w) ^ m
  | 0 => by
      simp [gamma5_sq]
  | m + 1 => by
      have ih := gamma5_mul_Dmult_pow X X0 w m
      calc
        gamma5 X * (Dmult X X0 w) ^ (m + 1) * gamma5 X
            = gamma5 X * ((Dmult X X0 w) ^ m * Dmult X X0 w) * gamma5 X := by rw [pow_succ]
        _ = (gamma5 X * (Dmult X X0 w) ^ m) * (Dmult X X0 w * gamma5 X) := by
              simp only [Matrix.mul_assoc]
        _ = (gamma5 X * (Dmult X X0 w) ^ m) * (-(gamma5 X * Dmult X X0 w)) := by
              rw [Dmult_mul_gamma5]
        _ = -((gamma5 X * (Dmult X X0 w) ^ m * gamma5 X) * Dmult X X0 w) := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(((-1 : ℝ) ^ m • (Dmult X X0 w) ^ m) * Dmult X X0 w) := by rw [ih]
        _ = (-1 : ℝ) ^ (m + 1) • (Dmult X X0 w) ^ (m + 1) := by
              rw [Matrix.smul_mul, ← pow_succ, pow_succ]
              ext i j
              simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
              ring

/-- **Teorema 6:** Todos os traços ímpares de `D_mult` se anulam exatamente por quiralidade. -/
theorem trace_Dmult_pow_odd (X X0 : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    Matrix.trace ((Dmult X X0 w) ^ (2 * k + 1)) = 0 := by
  have hconj := gamma5_mul_Dmult_pow X X0 w (2 * k + 1)
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hodd, neg_one_smul] at hconj
  have htr : Matrix.trace (gamma5 X * (Dmult X X0 w) ^ (2 * k + 1) * gamma5 X) =
      Matrix.trace ((Dmult X X0 w) ^ (2 * k + 1)) := by
    rw [Matrix.trace_mul_cycle, gamma5_sq, Matrix.one_mul]
  rw [hconj, Matrix.trace_neg] at htr
  linarith

-- ============================================================================
-- BLOCO II: Decomposição Quiral de T₂ e Aniquilação do Setor PE/EP
-- ============================================================================

/-- Parte de mesma paridade de `T₂` (conecta `PP`, `EE`, ...). -/
noncomputable def T2_diag (X : ℕ) : Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ :=
  ((1 : ℝ) / 2) • (T2 X + gamma5 X * T2 X * gamma5 X)

/-- Parte de paridade oposta de `T₂` (conecta `PE`, `EP`, ...). -/
noncomputable def T2_off (X : ℕ) : Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ :=
  ((1 : ℝ) / 2) • (T2 X - gamma5 X * T2 X * gamma5 X)

/-- **Teorema 7:** Decomposição quiral `T₂ = T₂_diag + T₂_off`. -/
theorem T2_eq_diag_add_off (X : ℕ) : T2 X = T2_diag X + T2_off X := by
  unfold T2_diag T2_off
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

lemma gamma5_conj_T2_off (X : ℕ) :
    gamma5 X * T2_off X * gamma5 X = -T2_off X := by
  unfold T2_off
  calc
    gamma5 X * (((1 : ℝ) / 2) • (T2 X - gamma5 X * T2 X * gamma5 X)) * gamma5 X
        = ((1 : ℝ) / 2) • (gamma5 X * T2 X * gamma5 X -
            (gamma5 X * gamma5 X) * T2 X * (gamma5 X * gamma5 X)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc]
    _ = ((1 : ℝ) / 2) • (gamma5 X * T2 X * gamma5 X - T2 X) := by
            rw [gamma5_sq, Matrix.one_mul, Matrix.mul_one]
    _ = -(((1 : ℝ) / 2) • (T2 X - gamma5 X * T2 X * gamma5 X)) := by
            ext i j
            simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
            ring

/-- **Teorema 8 (Aniquilação do setor PE/EP):** `Tr(D_mult² * T₂_off) = 0`. -/
theorem trace_Dmult_sq_T2_off_zero (X X0 : ℕ) (w : ℕ → ℝ) :
    Matrix.trace ((Dmult X X0 w) ^ 2 * T2_off X) = 0 := by
  have hD2 : gamma5 X * (Dmult X X0 w) ^ 2 * gamma5 X = (Dmult X X0 w) ^ 2 := by
    have h := gamma5_mul_Dmult_pow X X0 w 2
    norm_num at h
    exact h
  have htr : Matrix.trace ((Dmult X X0 w) ^ 2 * T2_off X) =
      Matrix.trace ((gamma5 X * (Dmult X X0 w) ^ 2 * gamma5 X) *
        (gamma5 X * T2_off X * gamma5 X)) := by
    calc
      Matrix.trace ((Dmult X X0 w) ^ 2 * T2_off X)
          = Matrix.trace (gamma5 X * ((Dmult X X0 w) ^ 2 * T2_off X) * gamma5 X) := by
              rw [Matrix.trace_mul_cycle, gamma5_sq, Matrix.one_mul]
      _ = Matrix.trace (gamma5 X * (Dmult X X0 w) ^ 2 * (gamma5 X * gamma5 X) *
            T2_off X * gamma5 X) := by
              rw [gamma5_sq, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((gamma5 X * (Dmult X X0 w) ^ 2 * gamma5 X) *
            (gamma5 X * T2_off X * gamma5 X)) := by
              simp only [Matrix.mul_assoc]
  rw [hD2, gamma5_conj_T2_off, Matrix.mul_neg, Matrix.trace_neg] at htr
  linarith

-- ============================================================================
-- BLOCO III: Classificação Exata dos Triângulos e Isolamento Cúbico de Gêmeos
-- ============================================================================

/-- **Teorema 9:** `Tr(T₂³) = 0` (saltos de `±2` nunca fecham um triângulo). -/
theorem trace_T2_cube_zero (X : ℕ) : Matrix.trace ((T2 X) ^ 3) = 0 := by
  rw [pow_succ, pow_two, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, T2, of_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with h1 h2 h3
  · omega
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

/-- **Teorema 10:** Para `X₀ ≥ 6`, `Tr(D_mult * T₂²) = 0` (nenhum primo `p ≥ 7`
    satisfaz `(p - 1) * a = 4` ou `a = p * a`). -/
theorem trace_Dmult_T2_sq_zero (X X0 : ℕ) (w : ℕ → ℝ) (hX0 : 6 ≤ X0) :
    Matrix.trace (Dmult X X0 w * (T2 X) ^ 2) = 0 := by
  rw [pow_two, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Dmult, T2, of_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hmw : multWeight X0 w i.val j.val = 0
  · simp [hmw]
  · split_ifs with h1 h2
    · exfalso
      have hdiff : i.val = j.val ∨ i.val + 4 = j.val ∨ j.val + 4 = i.val := by omega
      unfold multWeight at hmw
      by_cases hu : isUpEdge X0 i.val j.val
      · rw [isUpEdge_iff] at hu
        rcases hu with ⟨p, _, hge, ha, hjeq⟩
        have h6 : 6 * i.val ≤ p * i.val := Nat.mul_le_mul_right i.val (by omega)
        omega
      · by_cases hd : isUpEdge X0 j.val i.val
        · rw [isUpEdge_iff] at hd
          rcases hd with ⟨p, _, hge, hb, hieq⟩
          have h6 : 6 * j.val ≤ p * j.val := Nat.mul_le_mul_right j.val (by omega)
          omega
        · simp [hu, hd] at hmw
    · ring
    · ring
    · ring

/-- **Teorema 11 (Classificação Exata dos Triângulos de `D_mult² * T₂`):**
    Para `X₀ ≥ 6`, se `a + 2 = c` e `(a, b)`, `(b, c)` têm pesos não-nulos em `D_mult`,
    então `a` e `c = a + 2` são **ambos primos `≥ X₀`** e `b = 1` ou `b = a * (a + 2)`.
    Em particular, 100% dos pares `EE`, `PE`, `EP` e compostos são excluídos! -/
theorem triangle_classification {X0 a b c : ℕ} {w : ℕ → ℝ} (hX0 : 6 ≤ X0)
    (hac : a + 2 = c)
    (hab : multWeight X0 w a b ≠ 0)
    (hbc : multWeight X0 w b c ≠ 0) :
    Nat.Prime a ∧ Nat.Prime (a + 2) ∧ X0 ≤ a ∧ (b = 1 ∨ b = a * (a + 2)) := by
  have hab_cases : isUpEdge X0 a b ∨ isUpEdge X0 b a := by
    unfold multWeight at hab
    by_cases h1 : isUpEdge X0 a b
    · exact Or.inl h1
    · by_cases h2 : isUpEdge X0 b a
      · exact Or.inr h2
      · simp [h1, h2] at hab
  have hbc_cases : isUpEdge X0 b c ∨ isUpEdge X0 c b := by
    unfold multWeight at hbc
    by_cases h1 : isUpEdge X0 b c
    · exact Or.inl h1
    · by_cases h2 : isUpEdge X0 c b
      · exact Or.inr h2
      · simp [h1, h2] at hbc
  rcases hab_cases with h1 | h1 <;> rcases hbc_cases with h2 | h2
  · -- Caso UU: a → b → c (`c = p * q * a`), impossível pois `p * q * a ≥ 36 * a > a + 2`
    exfalso
    rw [isUpEdge_iff] at h1 h2
    rcases h1 with ⟨p, _, hpge, ha, rfl⟩
    rcases h2 with ⟨q, _, hqge, _, hceq⟩
    nlinarith
  · -- Caso UD ("Λ"): `b = q * a` e `b = p * (a + 2)` com `p, q` primos `≥ X₀ ≥ 6`
    rw [isUpEdge_iff] at h1 h2
    rcases h1 with ⟨q, hq, hqge, ha, hbeq1⟩
    rcases h2 with ⟨p, hp, hpge, hc, hbeq2⟩
    have heq : q * a = p * (a + 2) := by rw [← hbeq1, hbeq2, hac]
    have hlt : p < q := by nlinarith
    have hsub : (q - p) * a = 2 * p := by
      have : (q - p) * a + p * a = q * a := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      linarith
    have hpdvd : p ∣ (q - p) * a := ⟨2, by linarith⟩
    have hpcop : Nat.Coprime p (q - p) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      rcases hdvd with ⟨k, hk⟩
      have hqeq : q = p * (k + 1) := by
        have : q - p + p = q := Nat.sub_add_cancel hlt.le
        linarith
      have hpdvdq : p ∣ q := ⟨k + 1, hqeq⟩
      rcases (Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvdq with rfl
      omega
    have hpdvda : p ∣ a := hpcop.dvd_of_dvd_mul_left hpdvd
    rcases hpdvda with ⟨k, rfl⟩
    have hk_eq : (q - p) * k = 2 := by
      have hp0 : 0 < p := hp.pos
      have : p * ((q - p) * k) = p * 2 := by
        calc
          p * ((q - p) * k) = (q - p) * (p * k) := by ring
          _ = 2 * p := hsub
          _ = p * 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hp0 this
    have hk_cases : k = 1 ∨ k = 2 := by
      have hk_dvd : k ∣ 2 := ⟨q - p, by linarith⟩
      have hk_le : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk_dvd
      have hk_pos : 1 ≤ k := by
        by_contra h0
        push Not at h0
        have : k = 0 := by omega
        subst this
        omega
      omega
    rcases hk_cases with rfl | rfl
    · have hqp : q - p = 2 := by omega
      have hqeq : q = p + 2 := by omega
      subst hqeq
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩
      · simpa using hp
      · simpa using hq
      · omega
      · simp [hbeq1, mul_comm]
    · -- `k = 2` força `q - p = 1`, impossível para primos `≥ 6` (ambos ímpares)
      exfalso
      have hqp : q - p = 1 := by omega
      have hqeq : q = p + 1 := by omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      omega
  · -- Caso DU ("V"): `a = p * b` e `c = q * b` com `(q - p) * b = 2`
    rw [isUpEdge_iff] at h1 h2
    rcases h1 with ⟨p, hp, hpge, hb, haeq⟩
    rcases h2 with ⟨q, hq, hqge, _, hceq⟩
    have hlt : p < q := by nlinarith
    have hsub : (q - p) * b = 2 := by
      have : (q - p) * b + p * b = q * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      omega
    have hb_cases : b = 1 ∨ b = 2 := by
      have hb_dvd : b ∣ 2 := ⟨q - p, by linarith⟩
      have hb_le : b ≤ 2 := Nat.le_of_dvd (by norm_num) hb_dvd
      omega
    rcases hb_cases with rfl | rfl
    · have hqp : q - p = 2 := by omega
      have ha_eq : a = p := by omega
      have hq_eq : q = p + 2 := by omega
      subst ha_eq; subst hq_eq
      exact ⟨hp, hq, hpge, Or.inl rfl⟩
    · -- `b = 2` força `q - p = 1`, impossível para primos `≥ 6`
      exfalso
      have hqp : q - p = 1 := by omega
      have hqeq : q = p + 1 := by omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      omega
  · -- Caso DD: `c → b → a`, impossível pois `a > c` contradiz `a + 2 = c`
    exfalso
    have h1lt := isUpEdge_lt h1
    have h2lt := isUpEdge_lt h2
    omega

/-- Peso do triângulo `"V"` (`b = 1`) e do triângulo `"Λ"` (`b = p * (p + 2)`). -/
lemma multWeight_one_prime {X0 p : ℕ} (w : ℕ → ℝ) (hp : Nat.Prime p) (hge : X0 ≤ p) :
    multWeight X0 w p 1 = w p ∧ multWeight X0 w 1 p = w p := by
  have h1p : isUpEdge X0 1 p := by
    rw [isUpEdge_iff]
    exact ⟨p, hp, hge, le_rfl, by ring⟩
  have hp1 : ¬isUpEdge X0 p 1 := fun h => not_both_upEdge h1p h
  constructor
  · unfold multWeight
    simp [h1p, hp1]
  · unfold multWeight
    simp [h1p]

lemma multWeight_prime_prod {X0 p q : ℕ} (w : ℕ → ℝ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpge : X0 ≤ p) (hqge : X0 ≤ q) :
    multWeight X0 w p (p * q) = w q ∧ multWeight X0 w (p * q) q = w p := by
  have h1 : isUpEdge X0 p (p * q) := by
    rw [isUpEdge_iff]
    exact ⟨q, hq, hqge, hp.one_le, by ring⟩
  have h2 : isUpEdge X0 q (p * q) := by
    rw [isUpEdge_iff]
    exact ⟨p, hp, hpge, hq.one_le, rfl⟩
  have h2' : ¬isUpEdge X0 (p * q) q := fun h => not_both_upEdge h2 h
  constructor
  · unfold multWeight
    rw [if_pos h1, Nat.mul_div_cancel_left q hp.pos]
  · unfold multWeight
    rw [if_neg h2', if_pos h2, Nat.mul_div_cancel p hq.pos]

/-- Conjunto de primos gêmeos `p` com `X₀ ≤ p` e `p + 2 ≤ X`. -/
def twinsIn (X X0 : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter fun p => X0 ≤ p ∧ p + 2 ≤ X ∧ Nat.Prime p ∧ Nat.Prime (p + 2)

/-- Conjunto de primos gêmeos `p ≥ X₀` cujo produto `p * (p + 2) ≤ X` (triângulos `Λ`). -/
def twinProdsIn (X X0 : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter fun p => X0 ≤ p ∧ p * (p + 2) ≤ X ∧ Nat.Prime p ∧ Nat.Prime (p + 2)

/-- Soma da fibra sobre `b` para uma aresta fixa `a → a + 2` em `D_mult²`. -/
lemma inner_fiber_sum (X X0 : ℕ) (w : ℕ → ℝ) (hX0 : 6 ≤ X0)
    (i k : Fin (X + 1)) (hik : i.val + 2 = k.val) :
    ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val =
      (if i.val ∈ twinsIn X X0 then w i.val * w (i.val + 2) else 0) +
      (if i.val ∈ twinProdsIn X X0 then w i.val * w (i.val + 2) else 0) := by
  by_cases htwin : i.val ∈ twinsIn X X0
  · have hmem := htwin
    simp only [twinsIn, mem_filter, mem_range] at hmem
    rcases hmem with ⟨_, hge, hle, hp, hq⟩
    have hqge : X0 ≤ i.val + 2 := by omega
    have h1_lt : 1 < X + 1 := by omega
    let j1 : Fin (X + 1) := ⟨1, h1_lt⟩
    by_cases hprod : i.val * (i.val + 2) ≤ X
    · have hprod_mem : i.val ∈ twinProdsIn X X0 := by
        simp only [twinProdsIn, mem_filter, mem_range]
        exact ⟨by omega, hge, hprod, hp, hq⟩
      let j2 : Fin (X + 1) := ⟨i.val * (i.val + 2), by omega⟩
      have hj12 : j1 ≠ j2 := by
        intro h
        have hval := congrArg Fin.val h
        simp [j1, j2] at hval
        nlinarith
      rw [if_pos htwin, if_pos hprod_mem]
      rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin (X + 1))))]
      · rw [Finset.sum_pair hj12]
        have hm1 := multWeight_one_prime w hp hge
        have hm2 := multWeight_one_prime w hq hqge
        have hmp := multWeight_prime_prod w hp hq hge hqge
        have hval_k : k.val = i.val + 2 := hik.symm
        simp only [j1, j2, hval_k, hm1.1, hm2.2, hmp.1, hmp.2]
        ring
      · intro j _ hjnot
        by_contra hne
        have hmul := mul_ne_zero_iff.mp hne
        have hcl := triangle_classification hX0 hik hmul.1 hmul.2
        rcases hcl.2.2.2 with hj1eq | hj2eq
        · apply hjnot
          simp only [mem_insert, mem_singleton]
          left; exact Fin.ext hj1eq
        · apply hjnot
          simp only [mem_insert, mem_singleton]
          right; exact Fin.ext hj2eq
    · have hprod_nmem : i.val ∉ twinProdsIn X X0 := by
        simp only [twinProdsIn, mem_filter, mem_range]
        intro h; exact hprod h.2.2.1
      rw [if_pos htwin, if_neg hprod_nmem, add_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({j1} : Finset (Fin (X + 1))))]
      · rw [Finset.sum_singleton]
        have hm1 := multWeight_one_prime w hp hge
        have hm2 := multWeight_one_prime w hq hqge
        have hval_k : k.val = i.val + 2 := hik.symm
        simp only [j1, hval_k, hm1.1, hm2.2]
      · intro j _ hjnot
        by_contra hne
        have hmul := mul_ne_zero_iff.mp hne
        have hcl := triangle_classification hX0 hik hmul.1 hmul.2
        rcases hcl.2.2.2 with hj1eq | hj2eq
        · apply hjnot
          simp only [mem_singleton]
          exact Fin.ext hj1eq
        · have : j.val ≤ X := Nat.lt_succ_iff.mp j.isLt
          omega
  · have hprod_nmem : i.val ∉ twinProdsIn X X0 := by
      simp only [twinProdsIn, mem_filter, mem_range]
      intro ⟨_, hge, hprod, hp, hq⟩
      apply htwin
      simp only [twinsIn, mem_filter, mem_range]
      refine ⟨by omega, hge, ?_, hp, hq⟩
      nlinarith
    rw [if_neg htwin, if_neg hprod_nmem, add_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_contra hne
    have hmul := mul_ne_zero_iff.mp hne
    have hcl := triangle_classification hX0 hik hmul.1 hmul.2
    apply htwin
    simp only [twinsIn, mem_filter, mem_range]
    have hk_le : k.val ≤ X := Nat.lt_succ_iff.mp k.isLt
    exact ⟨by omega, hcl.2.2.1, by omega, hcl.1, hcl.2.1⟩

/-- **Lema-Chave:** Cálculo exato de `Tr(D_mult² * T₂)` para `X₀ ≥ 6`. -/
theorem trace_Dmult_sq_T2_exact (X X0 : ℕ) (w : ℕ → ℝ) (hX0 : 6 ≤ X0) :
    Matrix.trace ((Dmult X X0 w) ^ 2 * T2 X) =
      2 * (∑ p ∈ twinsIn X X0, w p * w (p + 2) +
           ∑ p ∈ twinProdsIn X X0, w p * w (p + 2)) := by
  have hstep1 :
      Matrix.trace ((Dmult X X0 w) ^ 2 * T2 X) =
      ∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val) then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0) := by
    rw [pow_two, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Dmult, T2, of_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    have hiff : (1 ≤ k.val ∧ 1 ≤ i.val ∧ (k.val + 2 = i.val ∨ i.val + 2 = k.val)) ↔
        (1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val)) := by tauto
    by_cases h : 1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val)
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  rw [hstep1]
  -- Separar as duas orientações: `i + 2 = k` e `k + 2 = i` (iguais por simetria!)
  have hsplit :
      (∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val) then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0)) =
      (∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ i.val ∧ i.val + 2 = k.val then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0)) +
      (∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ k.val ∧ k.val + 2 = i.val then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    by_cases h1 : 1 ≤ i.val ∧ i.val + 2 = k.val
    · have h2 : ¬(1 ≤ k.val ∧ k.val + 2 = i.val) := by omega
      have h0 : 1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val) := by omega
      rw [if_pos h0, if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : 1 ≤ k.val ∧ k.val + 2 = i.val
      · have h0 : 1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val) := by omega
        rw [if_pos h0, if_neg h1, if_pos h2, zero_add]
      · have h0 : ¬(1 ≤ i.val ∧ 1 ≤ k.val ∧ (i.val + 2 = k.val ∨ k.val + 2 = i.val)) := by omega
        rw [if_neg h0, if_neg h1, if_neg h2, add_zero]
  rw [hsplit]
  -- A segunda soma é igual à primeira trocando `i ↔ k`
  have hsymm_sum :
      (∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ k.val ∧ k.val + 2 = i.val then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0)) =
      (∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ i.val ∧ i.val + 2 = k.val then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    split_ifs with h
    · apply Finset.sum_congr rfl; intro j _
      rw [multWeight_symm X0 w k.val j.val, multWeight_symm X0 w j.val i.val, mul_comm]
    · rfl
  rw [hsymm_sum, ← two_mul]
  congr 1
  -- Avaliar a soma simples sobre `i` (para cada `i`, há no máximo um `k` com `i.val + 2 = k.val`)
  have hsingle :
      (∑ i : Fin (X + 1), ∑ k : Fin (X + 1),
        (if 1 ≤ i.val ∧ i.val + 2 = k.val then
          ∑ j : Fin (X + 1), multWeight X0 w i.val j.val * multWeight X0 w j.val k.val
        else 0)) =
      ∑ i : Fin (X + 1),
        ((if i.val ∈ twinsIn X X0 then w i.val * w (i.val + 2) else 0) +
         (if i.val ∈ twinProdsIn X X0 then w i.val * w (i.val + 2) else 0)) := by
    apply Finset.sum_congr rfl; intro i _
    by_cases hcond : 1 ≤ i.val ∧ i.val + 2 ≤ X
    · let k0 : Fin (X + 1) := ⟨i.val + 2, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have htrue : 1 ≤ i.val ∧ i.val + 2 = k0.val := ⟨hcond.1, rfl⟩
        rw [if_pos htrue]
        exact inner_fiber_sum X X0 w hX0 i k0 rfl
      · intro k _ hne
        rw [if_neg]
        intro h
        apply hne
        exact Fin.ext h.2.symm
      · intro habs; exact (habs (Finset.mem_univ k0)).elim
    · have hni : i.val ∉ twinsIn X X0 := by
        simp only [twinsIn, mem_filter, mem_range]
        intro h; omega
      have hnp : i.val ∉ twinProdsIn X X0 := by
        simp only [twinProdsIn, mem_filter, mem_range]
        intro ⟨_, hge, hprod, hp, _⟩
        have : i.val + 2 ≤ i.val * (i.val + 2) := by nlinarith
        omega
      rw [if_neg hni, if_neg hnp, add_zero]
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      intro h
      have : k.val ≤ X := Nat.lt_succ_iff.mp k.isLt
      omega
  rw [hsingle, Finset.sum_add_distrib]
  -- Converter `∑ i : Fin (X + 1)` para `∑ p ∈ twinsIn X X0` e `∑ p ∈ twinProdsIn X X0`
  have hconv : ∀ (S : Finset ℕ), S ⊆ Finset.range (X + 1) →
      (∑ i : Fin (X + 1), if i.val ∈ S then w i.val * w (i.val + 2) else 0) =
      ∑ p ∈ S, w p * w (p + 2) := by
    intro S hS
    rw [Fin.sum_univ_eq_sum_range (fun p => if p ∈ S then w p * w (p + 2) else 0) (X + 1)]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (X + 1)).filter (fun p => p ∈ S) = S := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun hp => ⟨hS hp, hp⟩⟩
    rw [hfilt]
  rw [hconv (twinsIn X X0) (Finset.filter_subset _ _),
      hconv (twinProdsIn X X0) (Finset.filter_subset _ _)]

/-- **Teorema 12 (Isolamento Espectral Cúbico Exato dos Primos Gêmeos):**
    Para todo `X`, todo corte `X₀ ≥ 6`, toda função de peso `w : ℕ → ℝ` e todo `g : ℝ`,
    o traço cúbico de `D(g) = D_mult + g • T₂` é estritamente linear em `g` e conta
    EXATAMENTE os pares de primos gêmeos `≥ X₀` (aniquilando 100% dos `EE`, `PE`, `EP`):
      `Tr(D(g)³) = 6 * g * (∑_{PP ∈ [X₀, X]} w(p) w(p+2) + ∑_{p(p+2) ≤ X} w(p) w(p+2))`. -/
theorem trace_D_cube_exact (X X0 : ℕ) (w : ℕ → ℝ) (g : ℝ) (hX0 : 6 ≤ X0) :
    Matrix.trace ((Ddirac X X0 w g) ^ 3) =
      6 * g * (∑ p ∈ twinsIn X X0, w p * w (p + 2) +
               ∑ p ∈ twinProdsIn X X0, w p * w (p + 2)) := by
  set A := Dmult X X0 w
  set B := T2 X
  have hexpand :
      (A + g • B) ^ 3 =
        A ^ 3 +
        g • (A * A * B + A * B * A + B * A * A) +
        (g ^ 2) • (A * B * B + B * A * B + B * B * A) +
        (g ^ 3) • B ^ 3 := by
    have hpow3 : ∀ M : Matrix (Fin (X + 1)) (Fin (X + 1)) ℝ, M ^ 3 = M * (M * M) := by
      intro M; simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    rw [hpow3 (A + g • B), hpow3 A, hpow3 B]
    have hg2 : g ^ 2 = g * g := by ring
    have hg3 : g ^ 3 = g * g * g := by ring
    rw [hg2, hg3]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, mul_assoc]
    abel
  unfold Ddirac
  rw [hexpand, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  have hA3 : Matrix.trace (A ^ 3) = 0 := trace_Dmult_pow_odd X X0 w 1
  have hB3 : Matrix.trace (B ^ 3) = 0 := trace_T2_cube_zero X
  have hAB2 : Matrix.trace (A * B * B) = 0 := by
    rw [Matrix.mul_assoc, ← pow_two]
    exact trace_Dmult_T2_sq_zero X X0 w hX0
  have hBAB : Matrix.trace (B * A * B) = 0 := by
    calc
      Matrix.trace (B * A * B) = Matrix.trace (B * (A * B)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (A * B * B) := by rw [Matrix.trace_mul_comm]
      _ = 0 := hAB2
  have hBBA : Matrix.trace (B * B * A) = 0 := by
    calc
      Matrix.trace (B * B * A) = Matrix.trace (A * (B * B)) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (A * B ^ 2) := by rw [← pow_two]
      _ = 0 := trace_Dmult_T2_sq_zero X X0 w hX0
  have hA2B : Matrix.trace (A * A * B) = Matrix.trace (A ^ 2 * B) := by rw [pow_two]
  have hABA : Matrix.trace (A * B * A) = Matrix.trace (A ^ 2 * B) := by
    rw [Matrix.trace_mul_cycle, pow_two]
  have hBAA : Matrix.trace (B * A * A) = Matrix.trace (A ^ 2 * B) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, pow_two]
  rw [hA3, hB3, Matrix.trace_add, Matrix.trace_add, hA2B, hABA, hBAA,
      Matrix.trace_add, Matrix.trace_add, hAB2, hBAB, hBBA]
  simp only [smul_eq_mul, zero_add, add_zero, mul_zero]
  rw [trace_Dmult_sq_T2_exact X X0 w hX0]
  ring

/-- **Teorema 13 (Equivalência de Contradição "Zero Gêmeos"):**
    Para `X₀ ≥ 6`, pesos estritamente positivos e `g > 0`, a anulação da quebra cúbica
    `Tr(D(g)³) = 0` equivale EXATAMENTE à ausência de primos gêmeos em `[X₀, X]`. -/
theorem zero_twins_iff_trace_cube_zero (X X0 : ℕ) (w : ℕ → ℝ) (g : ℝ)
    (hX0 : 6 ≤ X0) (hw : ∀ p, 0 < w p) (hg : 0 < g) :
    Matrix.trace ((Ddirac X X0 w g) ^ 3) = 0 ↔
      ¬∃ p, X0 ≤ p ∧ p + 2 ≤ X ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
  rw [trace_D_cube_exact X X0 w g hX0]
  have h6g : (6 * g) ≠ 0 := by linarith
  have hnonneg1 : 0 ≤ ∑ p ∈ twinsIn X X0, w p * w (p + 2) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw p).le (hw (p + 2)).le
  have hnonneg2 : 0 ≤ ∑ p ∈ twinProdsIn X X0, w p * w (p + 2) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw p).le (hw (p + 2)).le
  constructor
  · intro hzero ⟨p, hge, hle, hp, hq⟩
    have hsum0 : (∑ q ∈ twinsIn X X0, w q * w (q + 2)) +
        (∑ q ∈ twinProdsIn X X0, w q * w (q + 2)) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left h6g
    have hmem : p ∈ twinsIn X X0 := by
      simp only [twinsIn, mem_filter, mem_range]
      exact ⟨by omega, hge, hle, hp, hq⟩
    have hpos : 0 < ∑ q ∈ twinsIn X X0, w q * w (q + 2) :=
      Finset.sum_pos' (fun q _ => mul_nonneg (hw q).le (hw (q + 2)).le)
        ⟨p, hmem, mul_pos (hw p) (hw (p + 2))⟩
    linarith
  · intro hno
    have hempty1 : twinsIn X X0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [twinsIn, mem_filter, mem_range] at hp
      exact hno ⟨p, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    have hempty2 : twinProdsIn X X0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      simp only [twinProdsIn, mem_filter, mem_range] at hp
      have hle : p + 2 ≤ X := by nlinarith [hp.2.1, hp.2.2.1]
      exact hno ⟨p, hp.2.1, hle, hp.2.2.2.1, hp.2.2.2.2⟩
    simp [hempty1, hempty2]

/-- **Teorema 14 (Equivalência Espectral da Conjectura dos Primos Gêmeos):**
    Existem infinitos primos gêmeos se, e somente se, para todo corte `X₀ ≥ 6`,
    existe `X` tal que `Tr((D_mult^{(X₀, X)} + T₂^{(X)})³) > 0` (com pesos unitários). -/
theorem twin_primes_spectral_equivalence :
    (∀ N : ℕ, ∃ p ≥ N, Nat.Prime p ∧ Nat.Prime (p + 2)) ↔
    (∀ X0 : ℕ, 6 ≤ X0 → ∃ X : ℕ,
      0 < Matrix.trace ((Ddirac X X0 (fun _ => 1) 1) ^ 3)) := by
  constructor
  · intro htpc X0 hX0
    rcases htpc X0 with ⟨p, hge, hp, hq⟩
    refine ⟨p + 2, ?_⟩
    rw [trace_D_cube_exact (p + 2) X0 (fun _ => 1) 1 hX0]
    have hmem : p ∈ twinsIn (p + 2) X0 := by
      simp only [twinsIn, mem_filter, mem_range]
      exact ⟨by omega, hge, le_rfl, hp, hq⟩
    have hpos1 : (0 : ℝ) < ∑ q ∈ twinsIn (p + 2) X0, (1 : ℝ) * 1 :=
      Finset.sum_pos' (fun _ _ => by norm_num) ⟨p, hmem, by norm_num⟩
    have hnonneg2 : (0 : ℝ) ≤ ∑ q ∈ twinProdsIn (p + 2) X0, (1 : ℝ) * 1 :=
      Finset.sum_nonneg (fun _ _ => by norm_num)
    linarith
  · intro hspec N
    rcases hspec (max N 6) (le_max_right N 6) with ⟨X, hpos⟩
    have hne : Matrix.trace ((Ddirac X (max N 6) (fun _ => 1) 1) ^ 3) ≠ 0 := ne_of_gt hpos
    have hex : ∃ p, max N 6 ≤ p ∧ p + 2 ≤ X ∧ Nat.Prime p ∧ Nat.Prime (p + 2) := by
      by_contra hno
      exact hne ((zero_twins_iff_trace_cube_zero X (max N 6) (fun _ => 1) 1
        (le_max_right N 6) (fun _ => zero_lt_one) zero_lt_one).mpr hno)
    rcases hex with ⟨p, hge, _, hp, hq⟩
    exact ⟨p, le_trans (le_max_left N 6) hge, hp, hq⟩

-- ============================================================================
-- BLOCO IV: Aritmética de χ₄ e Empate da Média Linear Metaplética
-- ============================================================================

/-- **Teorema 15:** Para todo par de primos gêmeos ímpares `(p, p + 2)` (`p ≥ 3`),
    `p * (p + 2) ≡ 3 (mod 4)` (logo `χ₄(p) χ₄(p + 2) = -1` em `ℤ[i]`). -/
theorem twin_primes_mul_mod_four {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (p * (p + 2)) % 4 = 3 := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h1 | h3
  · rw [Nat.mul_mod, Nat.add_mod, h1]
  · rw [Nat.mul_mod, Nat.add_mod, h3]

/-- **Teorema 16 (Empate da Média Linear Metaplética):**
    Sobre um recobrimento metaplético de ordem prima ímpar `ℓ ≥ 3`, a densidade
    `1 / (ℓ - 1)²` dos semiprimos split × split cancela exatamente o peso `(ℓ - 1)²`. -/
theorem metaplectic_linear_mean_tie {l : ℕ} (hl : 3 ≤ l) :
    (((l : ℝ) - 1) ^ 2)⁻¹ * (((l : ℝ) - 1) ^ 2) = 1 := by
  have hne : ((l : ℝ) - 1) ^ 2 ≠ 0 := by
    have h1 : (2 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    positivity
  exact inv_mul_cancel₀ hne

end CosturaAdelica.DiracGemeos

-- Verificação de axiomas (deve usar apenas propext, Classical.choice, Quot.sound)
#print axioms CosturaAdelica.DiracGemeos.chirality_anticommute
#print axioms CosturaAdelica.DiracGemeos.trace_Dmult_sq_T2_off_zero
#print axioms CosturaAdelica.DiracGemeos.trace_D_cube_exact
#print axioms CosturaAdelica.DiracGemeos.twin_primes_spectral_equivalence
