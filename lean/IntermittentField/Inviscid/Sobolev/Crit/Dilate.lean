module

public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
import IntermittentField.Inviscid.Sobolev.Hr.Bessel
import IntermittentField.Inviscid.Balance.Flux.Pairing
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# Dilation of `H^s_loc`

If `u(x) = 3^m u₀(3^{-m} x)` on `V` and `u ∈ H^s_loc(V)`, then `u₀ ∈ H^s_loc(3^{-m} V)`: the cutoffs
`ζ ∈ 𝓓(3^{-m}V)` dilate to cutoffs of `V`, and `H^s(ℝ^d)` is dilation invariant (`ivsob_hasSobolevNormLE_dilate`).
Used to transfer the critical exponent statement from `m = 0` to every `m` by (e.A.scaling).
-/

public section

open MeasureTheory Homogenization TopologicalSpace Set
open scoped Distributions Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- **Dilation invariance of `H^s_loc`.** -/
theorem ivsob_memLocal_dilate {s : ℝ} {c : ℝ} (hc : 0 < c) {V V' : Opens (Vec d)}
    (hV' : (V' : Set (Vec d)) = c⁻¹ • (V : Set (Vec d))) {u u₀ : Vec d → ℝ}
    (hu : ∀ x ∈ (V : Set (Vec d)), u x = c * u₀ (c⁻¹ • x))
    (h : SpontaneousStochasticity.MemLocalSobolev s V u) :
    SpontaneousStochasticity.MemLocalSobolev s V' u₀ := by
  intro ζ
  have hce : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  have hcont : Continuous fun x : Vec d ↦ c⁻¹ • x := continuous_const_smul c⁻¹
  have hpre : ∀ x, c⁻¹ • x ∈ tsupport ζ → x ∈ (V : Set (Vec d)) := fun x hx ↦ by
    have := ζ.tsupport_subset hx
    rw [hV'] at this
    simpa [smul_smul, hc.ne'] using (mem_smul_set_iff_inv_smul_mem₀ hce _ _).1 this
  have hsub : tsupport (fun x : Vec d ↦ ζ (c⁻¹ • x)) ⊆ V :=
    (closure_minimal (s := Function.support fun x : Vec d ↦ ζ (c⁻¹ • x))
      (t := (fun x : Vec d ↦ c⁻¹ • x) ⁻¹' tsupport ζ) (fun x hx ↦ subset_tsupport ζ hx)
      ((isClosed_tsupport ζ).preimage hcont)).trans hpre
  have hcs : HasCompactSupport fun x : Vec d ↦ ζ (c⁻¹ • x) :=
    ζ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero c⁻¹ hce)
  obtain ⟨C, hC⟩ := h ⟨fun x ↦ ζ (c⁻¹ • x), ζ.contDiff.comp (contDiff_const_smul c⁻¹), hcs, hsub⟩
  obtain ⟨C', hC'⟩ := ivsob_hasSobolevNormLE_dilate hc hC
  have hL := ivreg_hasSobolevNormLE_lin c⁻¹ 0 hC' hC'
  refine ⟨_, ivflux_hasSobolevNormLE_congr hL (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  simp only [zero_mul, add_zero]
  by_cases hx : x ∈ tsupport ζ
  · have hxV : c • x ∈ (V : Set (Vec d)) := by
      have := ζ.tsupport_subset hx
      rw [hV'] at this
      simpa using (mem_smul_set_iff_inv_smul_mem₀ hce _ _).1 this
    have h1 := hu _ hxV
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
    change c⁻¹ * (ζ (c⁻¹ • c • x) * u (c • x)) = _
    simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [h1]
    field_simp
  · have h0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0, smul_smul, hc.ne']

end IntermittentField
