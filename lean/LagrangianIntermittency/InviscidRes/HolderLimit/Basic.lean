module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Holderlocal.ClosedRepresentative

/-! # Hölder limits and continuous representatives

Deterministic tools for the passage to the limit in `L²_loc` of uniformly Hölder functions
(SS10:514, "by Arzelà–Ascoli and the convergence in `L²_loc`"; 06:89, "with this representative"):

* `lrlim_holder`: an `L²(U)`-limit of `K`-Hölder functions on an open `U` has a representative that
  is `K`-Hölder on `U` (a subsequence converges a.e., the pointwise limit is Hölder on a dense
  full-measure set, and the Hölder extension to the closure is taken from SS);
* `lrlim_eqOn`: two functions continuous on an open `U` that agree a.e. on `U` agree on `U`.
-/

public section

open MeasureTheory Filter Set Homogenization Topology

namespace LagrangianIntermittency

variable {d : ℕ}

private lemma vecNorm_sub_eq_euclideanDist (x y : Vec d) :
    Book.Ch02.vecNorm (x - y) = euclideanDist x y :=
  (euclideanNorm_eq_norm_ofVec (x - y)).symm

/-- Two functions continuous on an open set `U` that agree a.e. on `U` agree everywhere on `U`. -/
theorem lrlim_eqOn {U : Set (Vec d)} (hU : IsOpen U) {w w' : Vec d → ℝ}
    (hw : ContinuousOn w U) (hw' : ContinuousOn w' U)
    (h : w =ᵐ[volume.restrict U] w') : Set.EqOn w w' U := by
  intro x hx
  by_contra hne
  have hopen : IsOpen (U ∩ (fun y ↦ w y - w' y) ⁻¹' {0}ᶜ) :=
    (hw.sub hw').isOpen_inter_preimage hU isOpen_compl_singleton
  have hmem : x ∈ U ∩ (fun y ↦ w y - w' y) ⁻¹' {0}ᶜ :=
    ⟨hx, by simpa [sub_eq_zero] using hne⟩
  have hpos := hopen.measure_pos volume ⟨x, hmem⟩
  refine hpos.ne' (measure_mono_null ?_ ((ae_restrict_iff' hU.measurableSet).1 h))
  rintro y ⟨hyU, hy⟩
  exact fun hall ↦ hy (by simpa [sub_eq_zero] using hall hyU)

/-- An `L²(U)`-limit `u` of functions `v n`, all `K`-Hölder of exponent `α` on an open set `U`, has
a representative `w` (a.e. equal to `u` on `U`) that is `K`-Hölder of exponent `α` on `U`. -/
theorem lrlim_holder {U : Set (Vec d)} (hU : IsOpen U) {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    {v : ℕ → Vec d → ℝ} {u : Vec d → ℝ}
    (hv : ∀ n, ∀ x ∈ U, ∀ y ∈ U, |v n x - v n y| ≤ K * Book.Ch02.vecNorm (x - y) ^ α)
    (hlim : Tendsto (fun n ↦ eLpNorm (v n - u) 2 (volume.restrict U)) atTop (𝓝 0)) :
    ∃ w : Vec d → ℝ, w =ᵐ[volume.restrict U] u ∧
      ∀ x ∈ U, ∀ y ∈ U, |w x - w y| ≤ K * Book.Ch02.vecNorm (x - y) ^ α := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).exists_seq_tendsto_ae
  rw [ae_restrict_iff' hU.measurableSet] at hae
  set D : Set (Vec d) := {x ∈ U | Tendsto (fun i ↦ v (ns i) x) atTop (𝓝 (u x))} with hD
  have hnull : volume (U \ D) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    rintro x ⟨hxU, hxD⟩ hall
    exact hxD ⟨hxU, hall hxU⟩
  have hdense : U ⊆ closure D := by
    intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    have hpos := (ho.inter hU).measure_pos volume ⟨x, hxo, hx⟩
    by_contra hemp
    refine hpos.ne' (measure_mono_null ?_ hnull)
    rintro y ⟨hyo, hyU⟩
    exact ⟨hyU, fun hyD ↦ hemp ⟨y, hyo, hyD⟩⟩
  have hDhold : ∀ x ∈ D, ∀ y ∈ D, |u x - u y| ≤ K * euclideanDist x y ^ α := by
    intro x hx y hy
    have h1 : Tendsto (fun i ↦ |v (ns i) x - v (ns i) y|) atTop (𝓝 |u x - u y|) :=
      (hx.2.sub hy.2).abs
    refine le_of_tendsto h1 (Eventually.of_forall fun i ↦ ?_)
    rw [← vecNorm_sub_eq_euclideanDist]
    exact hv _ x hx.1 y hy.1
  obtain ⟨g, hgD, -, hg⟩ := SpontaneousStochasticity.Holderlocal.exists_closed_holderlocal_representative hα hK hDhold
  refine ⟨g, ?_, fun x hx y hy ↦ ?_⟩
  · rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    refine measure_mono_null ?_ hnull
    intro x hx
    obtain ⟨hxU, hx⟩ := Classical.not_imp.1 hx
    exact ⟨hxU, fun hxD ↦ hx (hgD hxD)⟩
  · rw [vecNorm_sub_eq_euclideanDist]
    exact hg x (hdense hx) y (hdense hy)

end LagrangianIntermittency
