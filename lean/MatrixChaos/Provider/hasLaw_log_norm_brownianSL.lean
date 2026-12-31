module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.chatAExp
public import MatrixChaos.Frozen.Defs.euclidNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Lengths.Law.Brownian
import MatrixChaos.Frozen.aHat_eq
import MatrixChaos.Frozen.bHat_eq
import MatrixChaos.Frozen.chatAExpK_eq

/-! Proof of `MatrixChaos.hasLaw_log_norm_brownianSL`: Proposition 2.6(ii), last sentence: `log |𝐅_t e|` has law
`𝒩(a t, b t)` and `E[|𝐅_t e|^p] = e^{A_d(p) t}`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.6(ii), last sentence: for `e ∈ S^{d-1}`, `log |𝐅_t e|` has the law
`𝒩(a t, b t)` and `E[|𝐅_t e|^p] = e^{A_d(p) t}` for every real `p`. -/
theorem hasLaw_log_norm_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (euclidNorm (brownianSL hG t ω *ᵥ e)))
        (gaussianReal (aHat d * t) (Real.toNNReal (bHat d * t))) P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (brownianSL hG t ω *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (brownianSL hG t ω *ᵥ e) ^ p ∂P = Real.exp (chatAExp d p * t) :=
  by
  let v : Fin 1 → Fin d → ℝ := fun _ => e
  have hv (a b : Fin 1) : v a ⬝ᵥ v b = if a = b then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim a b)]
    exact he
  have hkd : 1 ≤ d := by omega
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hn : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hd'.ne'
  have ha : aK d 1 = aHat d := by
    rw [aHat_eq hd, aK, Nat.cast_one, mul_one]
    have hp : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  have hb : bK d 1 = bHat d := by
    rw [bHat_eq hd, bK, Nat.cast_one, one_mul, div_mul_eq_div_div, div_self hn]
  have hA (p : ℝ) : chatAExpK d 1 p = chatAExp d p := by
    rw [chatAExpK_eq hd hkd p, Nat.cast_one, one_mul, div_self hn, one_mul]
  have hw (ω : Ω) : wedgeNorm (fun a => brownianSL hG t ω *ᵥ v a) =
      euclidNorm (brownianSL hG t ω *ᵥ e) := Lengths.wedgeNorm_fin_one_eq_euclidNorm _
  simpa only [ha, hb, hA, hw] using Lengths.brownianSL_wedge_fixed_time
    hd hG (le_refl 1) hkd hv t

end MatrixChaos.Provider
