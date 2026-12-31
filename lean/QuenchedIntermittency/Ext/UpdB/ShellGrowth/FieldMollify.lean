module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Mollification of bounded continuous functions

`mollify ψ g (x) = ∫ ψ(t) g(x - t) dt` for a smooth compactly supported kernel `ψ` and a continuous
function `g`: it is smooth, its derivatives fall on the kernel, and the derivatives of order at most
three are bounded by the `L¹` norms of the derivatives of the kernel times the supremum of `g` on
the part of space which the kernel sees. -/

public section

open MeasureTheory Homogenization
open scoped ContDiff Convolution

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The convolution `(ψ * g)(x) = ∫ ψ(t) g(x - t) dt`. -/
@[expose] noncomputable def mollify (ψ g : Vec d → ℝ) (x : Vec d) : ℝ := ∫ t, ψ t * g (x - t)

private theorem mollify_eq (ψ g : Vec d → ℝ) :
    mollify ψ g = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := rfl

theorem contDiff_mollify {ψ g : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hg : Continuous g) : ContDiff ℝ ∞ (mollify ψ g) := by
  rw [mollify_eq]
  exact hc.contDiff_convolution_left _ hψ hg.locallyIntegrable

/-- The derivatives of the convolution fall on the kernel. -/
theorem coordDeriv_mollify {ψ g : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hg : Continuous g) (c : Fin d) :
    coordDeriv c (mollify ψ g) = mollify (coordDeriv c ψ) g := by
  funext x
  have h := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (hψ.of_le (by simp)) hg.locallyIntegrable x
  have hex := (hc.fderiv ℝ).convolutionExists_left (μ := volume)
    ((ContinuousLinearMap.mul ℝ ℝ).precompL (Vec d)) (hψ.continuous_fderiv (by simp))
    hg.locallyIntegrable x
  rw [mollify_eq, coordDeriv, h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

theorem integrable_mollify {ψ g : Vec d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hg : Continuous g) (x : Vec d) : Integrable fun t ↦ ψ t * g (x - t) :=
  (hψ.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hc.mul_right

theorem abs_mollify_le {ψ g : Vec d → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) {K : ℝ}
    {x : Vec d} (hK : ∀ t, ψ t ≠ 0 → |g (x - t)| ≤ K) : |mollify ψ g x| ≤ (∫ t, |ψ t|) * K := by
  rw [← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun t ↦ abs_nonneg _) ((hψ.integrable_of_hasCompactSupport hc).abs.mul_const K)
    (ae_of_all _ fun t ↦ ?_))
  by_cases ht : ψ t = 0
  · simp [ht]
  · dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK t ht) (abs_nonneg _)

/-- The iterated partial derivative `∂_{c₁} ⋯ ∂_{c_n} f`. -/
@[expose] noncomputable def coordDerivs (l : List (Fin d)) (f : Vec d → ℝ) : Vec d → ℝ :=
  l.foldr coordDeriv f

theorem contDiff_coordDerivs {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ l : List (Fin d), ContDiff ℝ ∞ (coordDerivs l f)
  | [] => hf
  | c :: l => contDiff_coordDeriv (contDiff_coordDerivs hf l) c

theorem tsupport_coordDerivs_subset (f : Vec d → ℝ) :
    ∀ l : List (Fin d), tsupport (coordDerivs l f) ⊆ tsupport f
  | [] => subset_rfl
  | c :: l => (tsupport_coordDeriv_subset _ c).trans (tsupport_coordDerivs_subset f l)

theorem hasCompactSupport_coordDerivs {f : Vec d → ℝ} (hf : HasCompactSupport f)
    (l : List (Fin d)) : HasCompactSupport (coordDerivs l f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_coordDerivs_subset f l)

theorem coordDerivs_mollify {ψ g : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hg : Continuous g) :
    ∀ l : List (Fin d), coordDerivs l (mollify ψ g) = mollify (coordDerivs l ψ) g
  | [] => rfl
  | c :: l => by
    rw [coordDerivs, List.foldr_cons, ← coordDerivs, coordDerivs_mollify hψ hc hg l,
      coordDeriv_mollify (contDiff_coordDerivs hψ l) (hasCompactSupport_coordDerivs hc l) hg c]
    rfl

/-- The sum of the `L¹` norms of the partial derivatives of order at most three. -/
@[expose] noncomputable def kernelMass (ψ : Vec d → ℝ) : ℝ :=
  ∑ n : Fin 4, ∑ ι : Fin n → Fin d, ∫ t, |coordDerivs (List.ofFn ι) ψ t|

theorem kernelMass_nonneg (ψ : Vec d → ℝ) : 0 ≤ kernelMass ψ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

theorem integral_abs_coordDerivs_le (ψ : Vec d → ℝ) (l : List (Fin d)) (hl : l.length < 4) :
    ∫ t, |coordDerivs l ψ t| ≤ kernelMass ψ := by
  have h0 (n : Fin 4) (ι : Fin n → Fin d) : 0 ≤ ∫ t, |coordDerivs (List.ofFn ι) ψ t| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  calc
    _ = ∫ t, |coordDerivs (List.ofFn l.get) ψ t| := by rw [List.ofFn_get]
    _ ≤ ∑ ι : Fin l.length → Fin d, ∫ t, |coordDerivs (List.ofFn ι) ψ t| :=
      Finset.single_le_sum
        (f := fun ι : Fin l.length → Fin d ↦ ∫ t, |coordDerivs (List.ofFn ι) ψ t|)
        (fun ι _ ↦ h0 ⟨l.length, hl⟩ ι) (Finset.mem_univ l.get)
    _ ≤ _ := Finset.single_le_sum
      (f := fun n : Fin 4 ↦ ∑ ι : Fin n → Fin d, ∫ t, |coordDerivs (List.ofFn ι) ψ t|)
      (fun n _ ↦ Finset.sum_nonneg fun ι _ ↦ h0 n ι) (Finset.mem_univ ⟨l.length, hl⟩)

/-- The derivatives of order at most three of a convolution, bounded by the supremum of `g` on the
part of space which the kernel sees from `x`. -/
theorem abs_coordDerivs_mollify_le {ψ g : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hg : Continuous g) {K : ℝ} {x : Vec d} (hK0 : 0 ≤ K)
    (hK : ∀ t ∈ tsupport ψ, |g (x - t)| ≤ K) (l : List (Fin d)) (hl : l.length < 4) :
    |coordDerivs l (mollify ψ g) x| ≤ kernelMass ψ * K := by
  rw [coordDerivs_mollify hψ hc hg]
  refine (abs_mollify_le (contDiff_coordDerivs hψ l).continuous (hasCompactSupport_coordDerivs hc l)
    fun t ht ↦ hK t (tsupport_coordDerivs_subset ψ l (subset_tsupport _ ht))).trans ?_
  exact mul_le_mul_of_nonneg_right (integral_abs_coordDerivs_le ψ l hl) hK0

end QuenchedIntermittency.ShellGrowth
