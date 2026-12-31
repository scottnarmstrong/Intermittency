module

public import SpontaneousStochasticity.Holdercut.Cutoff
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Trace.Density

/-! # The common cutoff estimate for either sign of the shell stream -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Set
open SpontaneousStochasticity.Gauge SpontaneousStochasticity.Viscous
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

private theorem cutoff_smul_continuous {d : ℕ} (j : CutoffSample d) (s : ℝ) (L : ℤ) :
    Continuous (fun x => s • cutoff L j x) := by
  have h : Continuous (fun x : Vec d => cutoff L j x) :=
    continuous_matrix fun i k => continuous_cutoff_entry L j i k
  exact h.const_smul s

/-- Apply the deterministic cutoff proposition to the original finite shell
streams and the anchored infinite stream. The sign can be fixed to either
1 or −1 without changing the Hölder constant. -/
theorem holdercut_stream (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (nu s α : ℝ), 0 < nu → 0 < s →
    α ∈ Ioo 0 1 → ∀ (X : ℕ) (K : ℝ), 1 ≤ K →
    ∀ {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (sign : ℝ),
    let b := fun (l : ℤ) x => sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x
    let bInf := fun x => sign • anchoredStream hgamma j x
    (∀ l : ℤ, m ≤ l → HoldercutGridBound m y nu s α X K (b l)) →
    ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞ →
    ∀ u : H1Function (openCube y (3 ^ m)),
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x)
      (openCube y (3 ^ m)) u g →
    ∀ V : Set (Vec d), (V = openCube y (3 ^ (m - 1)) ∨
      (V = closure (openCube y (3 ^ m)) ∧ ∃ w : H10Function (openCube y (3 ^ m)),
        u = w.toH1Function)) →
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u.toFun ∧
      ContinuousOn v V ∧
      (V = closure (openCube y (3 ^ m)) →
        ∀ x ∈ closure (openCube y (3 ^ m)) \ openCube y (3 ^ m), v x = 0) ∧
      ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ α := by
  obtain ⟨C, hC, hdet⟩ := holdercut_cutoff d
  refine ⟨C, hC, ?_⟩
  intro m y nu s α hnu hs hα X K hK gamma hgamma j sign
  let b := fun (l : ℤ) x => sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x
  let bInf := fun x => sign • anchoredStream hgamma j x
  let c := fun l => sign • finiteShellIncrement j.1 0 l 0
  let Q := openCube y (3 ^ m)
  have hc : ∀ l, matTranspose (c l) = -c l := by
    intro l
    exact (Matrix.transpose_smul sign _).trans (by rw [finiteShellIncrement_skew, smul_neg])
  have hcont (L : Option ℤ) : Continuous (L.elim bInf b) := by
    cases L with
    | none => exact (anchoredStream_continuous hgamma j).const_smul sign
    | some L => exact cutoff_smul_continuous _ _ _
  have hmeas (L : Option ℤ) (i k : Fin d) : Measurable (fun x => (L.elim bInf b) x i k) :=
    ((hcont L).matrix_elem i k).measurable
  have hskew (L : Option ℤ) (x : Vec d) : matTranspose ((L.elim bInf b) x) = -(L.elim bInf b) x := by
    cases L with
    | none =>
      change matTranspose (sign • anchoredStream hgamma j x) = -(sign • anchoredStream hgamma j x)
      have hs' : (anchoredStream hgamma j x).transpose = -anchoredStream hgamma j x :=
        anchoredStream_skew hgamma j x
      rw [matTranspose, Matrix.transpose_smul, hs', smul_neg]
    | some l =>
      change matTranspose (sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x) =
        -(sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x)
      have hs' : (cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x).transpose =
          -cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x :=
        cutoff_skew l (cutoffSampleOfOmegaReg hgamma.1 j) x
      rw [matTranspose, Matrix.transpose_smul, hs', smul_neg]
  have hQ := Trace.trace_openCube_domain y (3 ^ m)
  have hbound (L : Option ℤ) : ∃ M : ℝ, ∀ x ∈ Q, ‖HilbertVec.applyMat ((L.elim bInf b) x)‖ ≤ M := by
    have hcomp := hQ.isBoundedDomain.isBounded.isCompact_closure
    have hnorm := (holdercut_applyMat_uniformContinuous.continuous.comp (hcont L)).norm
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image hnorm.continuousOn
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ (subset_closure hx))⟩
  have hlim := holdercut_anchored hgamma j sign hQ.isOpen.measurableSet hQ.isBoundedDomain.isBounded
  exact hdet m y nu s α hnu hs hα X K hK b bInf c
    (fun L i k => (hmeas L i k).indicator hQ.isOpen.measurableSet)
    (fun L x _ => hskew L x) hbound hc hlim

/-- The same estimate on the positive origin-centered triadic cubes used by
the killed operators. -/
theorem holdercut_stream_triadicCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ+) (nu s α : ℝ), 0 < nu → 0 < s →
    α ∈ Ioo 0 1 → ∀ (X : ℕ) (K : ℝ), 1 ≤ K →
    ∀ {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (sign : ℝ),
    let Q := (triadicCube d M : Set (Vec d))
    let m : ℤ := (M : ℕ)
    let b := fun (l : ℤ) x => sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x
    let bInf := fun x => sign • anchoredStream hgamma j x
    (∀ l : ℤ, m ≤ l → HoldercutGridBound m 0 nu s α X K (b l)) →
    ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
    ∀ u : H1Function Q,
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x) Q u g →
    ∀ V : Set (Vec d), (V = openCube 0 (3 ^ (m - 1)) ∨
      (V = closure Q ∧ ∃ w : H10Function Q, u = w.toH1Function)) →
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u.toFun ∧
      ContinuousOn v V ∧ (V = closure Q → ∀ x ∈ closure Q \ Q, v x = 0) ∧
      ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m 0 s u.toFun g * euclideanDist x z ^ α := by
  obtain ⟨C, hC, h⟩ := holdercut_stream d
  refine ⟨C, hC, ?_⟩
  intro M
  have hQ : (triadicCube d M : Set (Vec d)) = openCube 0 ((3 : ℝ) ^ ((M : ℕ) : ℤ)) := by
    rw [zpow_natCast]
    rfl
  simp only [hQ]
  exact h ((M : ℕ) : ℤ) 0

end SpontaneousStochasticity.Holdercut
