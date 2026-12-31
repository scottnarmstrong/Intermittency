module

public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE

/-!
# The Bessel carrier: linear combinations and monotonicity in the order

`sections/07-inviscid.tex:181-182`: `H^r(ℝ^d) ⊆ H^{r'}(ℝ^d)` for `r' ≤ r`, and `H^r` is a vector
space; both for SS's carrier `HasSobolevNormLE`.
-/

public section

namespace IntermittentField

open MeasureTheory TemperedDistribution Homogenization
open SpontaneousStochasticity

/-- A function of `H^t` is in `H^s` for `s ≤ t`, with a different constant. -/
theorem ivreg_hasSobolevNormLE_mono {d : ℕ} {s t C : ℝ} {f : Vec d → ℝ} (hst : s ≤ t)
    (h : HasSobolevNormLE t f C) : ∃ C', HasSobolevNormLE s f C' := by
  obtain ⟨u, v, hu, hv, -⟩ := h
  have ht : MemSobolev t 2 (Lp.toTemperedDistribution u) := ⟨v, hv⟩
  obtain ⟨v', hv'⟩ := ht.mono hst
  exact ⟨‖v'‖, u, v', hu, hv', le_rfl⟩

/-- The constant in `HasSobolevNormLE` may be increased. -/
theorem ivreg_hasSobolevNormLE_le {d : ℕ} {s A B : ℝ} {f : Vec d → ℝ} (h : HasSobolevNormLE s f A)
    (hAB : A ≤ B) : HasSobolevNormLE s f B :=
  let ⟨u, v, hu, hv, hn⟩ := h
  ⟨u, v, hu, hv, hn.trans hAB⟩

/-- Linear combinations in the Bessel carrier. -/
theorem ivreg_hasSobolevNormLE_lin {d : ℕ} {s A B : ℝ} {f g : Vec d → ℝ} (c c' : ℝ)
    (hf : HasSobolevNormLE s f A) (hg : HasSobolevNormLE s g B) :
    HasSobolevNormLE s (fun x ↦ c * f x + c' * g x) (|c| * A + |c'| * B) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hn₁⟩ := hf
  obtain ⟨u₂, v₂, hu₂, hv₂, hn₂⟩ := hg
  refine ⟨(c : ℂ) • u₁ + (c' : ℂ) • u₂, (c : ℂ) • v₁ + (c' : ℂ) • v₂, ?_, ?_, ?_⟩
  · filter_upwards [hu₁, hu₂, Lp.coeFn_add ((c : ℂ) • u₁) ((c' : ℂ) • u₂), Lp.coeFn_smul (c : ℂ) u₁,
      Lp.coeFn_smul (c' : ℂ) u₂] with x h₁ h₂ h₃ h₄ h₅
    rw [h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, h₁, h₂]
    simp
  · set T := Lp.toTemperedDistributionCLM (E := EuclideanSpace ℝ (Fin d)) ℂ volume 2 with hT
    have h₁ : besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (T u₁) = T v₁ := hv₁
    have h₂ : besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (T u₂) = T v₂ := hv₂
    show besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (T ((c : ℂ) • u₁ + (c' : ℂ) • u₂)) =
      T ((c : ℂ) • v₁ + (c' : ℂ) • v₂)
    simp only [map_add, map_smul, h₁, h₂]
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hn₁ (abs_nonneg _)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hn₂ (abs_nonneg _)

end IntermittentField
