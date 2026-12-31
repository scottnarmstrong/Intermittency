module

public import SpontaneousStochasticity.Composite.CutoffTileTransport
import SpontaneousStochasticity.Composite.CutoffDefectTail
import SpontaneousStochasticity.Composite.DefectTiling
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Tails and moments of the cutoff defect above the cutoff scale -/

public section

namespace SpontaneousStochasticity.Composite

open Algsuperdiff.Section3 Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Provider.BadEvents
open SpontaneousStochasticity.CoarseObservables
open scoped ENNReal

private theorem scale_tiles_card {d : ℕ} (Q : TriadicCube d) (l : ℕ) :
    (descendantsAtScale Q (Q.scale - (l : ℤ))).card = 3 ^ (d * l) := by
  rw [descendantsAtScale_eq_descendantsAtDepth Q (sub_le_self _ (Int.natCast_nonneg l))]
  have he : (Q.scale - (Q.scale - (l : ℤ))).toNat = l := by omega
  rw [he, descendantsAtDepth_card, pow_mul]

private theorem large_defect_aestronglyMeasurable {d : ℕ} [NeZero d] (M : ABKModel d)
    (Q : TriadicCube d) (m : ℤ) {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable (fun ω => HomogenizationErrorOnCube Q s .infinity (.finite 2)
      (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix (Annealed.sigmaBar M m : ℝ)))
      (Cutoff.cutoffSampleLaw M).toMeasure := by
  let S := Annealed.sigmaBar M m
  let F := Observable.cutoffHomogenizationErrorRepresentative M m Q.scale hs S
  let T := Cutoff.translateCutoffSample (triadicCubeShift Q)
  have hT : MeasurePreserving T (Cutoff.cutoffSampleLaw M).toMeasure
      (Cutoff.cutoffSampleLaw M).toMeasure :=
    ⟨Cutoff.measurable_translateCutoffSample _, Cutoff.map_translateCutoffSample_cutoffSampleLaw M _⟩
  have hm : Measurable F := Observable.measurable_cutoffHomogenizationErrorRepresentative M m Q.scale hs S
  refine (hm.comp hT.measurable).aestronglyMeasurable.congr ?_
  have hraw := Observable.cutoffHomogenizationErrorRaw_ae_eq_representative M m Q.scale hs S
  filter_upwards [hT.quasiMeasurePreserving.ae hraw] with ω hw
  change Observable.cutoffHomogenizationErrorRepresentative M m Q.scale hs S (T ω) = _
  rw [← hw, Observable.cutoffHomogenizationErrorRaw_characterization]
  exact (homogenizationErrorOnCube_translateCutoffSample M m Q s _ _ (scalarMatrix S.1) ω).symm

private theorem large_defect_finite_tiling {d : ℕ} [NeZero d] (M : ABKModel d)
    (Q : TriadicCube d) (l : ℕ) (u v C : ℝ) (hC : 0 < C)
    (htile : ∀ (a : TriadicCoeffFamily d) (S : {r : ℝ // 0 < r}),
      HomogenizationErrorOnCube Q v .infinity (.finite 2) a (scalarMatrix S.1) ≤
        C * finsetSupReal (descendantsAtScale Q (Q.scale - (l : ℤ)))
          (fun W => HomogenizationErrorOnCube W u .infinity (.finite 2) a (scalarMatrix S.1)))
    (hu : 0 < u) :
    let m := Q.scale - (l : ℤ)
    let T := descendantsAtScale Q m
    let a := Cutoff.coefficientCutoffTriadicCoeffFamily M m
    let E := fun ω => HomogenizationErrorOnCube Q v .infinity (.finite 2) (a ω)
        (scalarMatrix (Annealed.sigmaBar M m : ℝ))
    let X := fun W => Observable.cutoffHomogenizationError M m ⟨u, hu⟩ ∘
      Cutoff.translateCutoffSample (triadicCubeShift W)
    ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, E ω ≤ C * finsetSupReal T (fun W => X W ω) := by
  intro m T a E X
  have htile_eq : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ W : T,
      HomogenizationErrorOnCube W.1 u .infinity (.finite 2) (a ω)
        (scalarMatrix (Annealed.sigmaBar M m : ℝ)) = X W.1 ω := by
    refine Filter.eventually_all.2 fun W => ?_
    have hscale : W.1.scale = m := descendant_scale_eq_of_mem_descendantsAtScale W.2
    have hh := cutoff_tile_defect_ae_eq M W.1 ⟨u, hu⟩
    dsimp only at hh
    rw [hscale] at hh
    exact hh
  filter_upwards [htile_eq] with ω hω
  refine (htile (a ω) (Annealed.sigmaBar M m)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact finsetSupReal_mono T (descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg l)))
    (fun W hW => (hω ⟨W, hW⟩).le)

private theorem cutoff_max_tail {d : ℕ} {M : ABKModel d} {Q : TriadicCube d} {l : ℕ}
    {E : Cutoff.CutoffSample d → ℝ} {C t A : ℝ} (hC : 0 < C)
    (X : TriadicCube d → Cutoff.CutoffSample d → ℝ)
    (hDom : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      E ω ≤ C * finsetSupReal (descendantsAtScale Q (Q.scale - (l : ℤ))) (fun W => X W ω))
    (hX : ∀ W ∈ descendantsAtScale Q (Q.scale - (l : ℤ)),
      (Cutoff.cutoffSampleLaw M).toMeasure.real {ω | t / C < X W ω} ≤ A) :
    (Cutoff.cutoffSampleLaw M).toMeasure.real {ω | t < E ω} ≤ (3 : ℝ) ^ (d * l) * A := by
  let T := descendantsAtScale Q (Q.scale - (l : ℤ))
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have ht : T.Nonempty := descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg l))
  have hs : ∀ᵐ ω ∂μ, ω ∈ {ω | t < E ω} → ω ∈ ⋃ W ∈ T, {ω | t / C < X W ω} := by
    filter_upwards [hDom] with ω hω hEt
    by_contra hb
    have hh : ∀ W ∈ T, X W ω ≤ t / C := by
      intro W hW
      by_contra! hW'
      exact hb (Set.mem_iUnion₂.mpr ⟨W, hW, hW'⟩)
    have hF := finsetSupReal_le T ht hh
    have hEt' : t < E ω := hEt
    have hCt : E ω ≤ C * (t / C) := hω.trans (mul_le_mul_of_nonneg_left hF hC.le)
    rw [mul_div_cancel₀ _ hC.ne'] at hCt
    exact hEt'.not_ge hCt
  calc
    _ ≤ μ.real (⋃ W ∈ T, {ω | t / C < X W ω}) := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)
    _ ≤ ∑ W ∈ T, μ.real {ω | t / C < X W ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _W ∈ T, A := Finset.sum_le_sum hX
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, scale_tiles_card]
      push_cast
      rfl

private theorem cutoff_max_norm {d : ℕ} {M : ABKModel d} {Q : TriadicCube d} {l : ℕ}
    {E : Cutoff.CutoffSample d → ℝ} {C p A : ℝ} (hC : 0 < C) (hp : 1 ≤ p)
    (hE : AEStronglyMeasurable E (Cutoff.cutoffSampleLaw M).toMeasure)
    (hE₀ : ∀ ω, 0 ≤ E ω)
    (X : TriadicCube d → Cutoff.CutoffSample d → ℝ) (hX₀ : ∀ W ω, 0 ≤ X W ω)
    (hDom : ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      E ω ≤ C * finsetSupReal (descendantsAtScale Q (Q.scale - (l : ℤ))) (fun W => X W ω))
    (hX : ∀ W ∈ descendantsAtScale Q (Q.scale - (l : ℤ)),
      eLpNorm (X W) (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤ ENNReal.ofReal A) :
    eLpNorm E (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
      ENNReal.ofReal (C * ((3 : ℝ) ^ (d * l) * A)) := by
  let T := descendantsAtScale Q (Q.scale - (l : ℤ))
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  let S := ∑ W ∈ T, X W
  have ht : T.Nonempty := descendantsAtScale_nonempty Q (sub_le_self _ (Int.natCast_nonneg l))
  have hdom' : ∀ᵐ ω ∂μ, ‖E ω‖ ≤ (C • S) ω := by
    filter_upwards [hDom] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hE₀ ω)]
    refine hω.trans (mul_le_mul_of_nonneg_left (finsetSupReal_le T ht ?_) hC.le)
    intro W hW
    simp only [S, Finset.sum_apply]
    exact Finset.single_le_sum (fun W _ => hX₀ W ω) hW
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hS : eLpNorm S (ENNReal.ofReal p) μ ≤ ENNReal.ofReal ((3 : ℝ) ^ (d * l) * A) := by
    calc
      _ ≤ ∑ W ∈ T, eLpNorm (X W) (ENNReal.ofReal p) μ := eLpNorm_sum_le hp₁
      _ ≤ ∑ _W ∈ T, ENNReal.ofReal A := Finset.sum_le_sum hX
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, scale_tiles_card,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
  refine (eLpNorm_mono_ae_real hE hdom').trans ?_
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hC.le,
    ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_right hS _

/-- At each positive threshold, the defect on the larger cube has the same
exponential suppression as on a tile, with a factor counting the tiles. The
moment constant may depend on the separation in scales. -/
theorem cutoff_large_cube_defect (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (u v : ℝ) (hu : 1 / 512 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      (∀ t : ℝ, 0 < t → ∃ b : ℝ, 0 < b ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (Q : TriadicCube d) (l : ℕ) (ν : {v : ℝ // 0 < v}),
            letI : NeZero d := ⟨by
              have := (cutoffABKModel P hP ν).shellPrefix.dimension
              omega⟩
            let M := cutoffABKModel P hP ν
            let m := Q.scale - (l : ℤ)
            let E := fun ω => HomogenizationErrorOnCube Q v .infinity (.finite 2)
              (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix (Annealed.sigmaBar M m : ℝ))
            (Cutoff.cutoffSampleLaw M).toMeasure.real {ω | t < E ω} ≤
              2 * Real.exp 1 * (3 : ℝ) ^ (d * l) * Real.exp (-b / γ)) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ l : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (Q : TriadicCube d) (ν : {v : ℝ // 0 < v}),
            letI : NeZero d := ⟨by
              have := (cutoffABKModel P hP ν).shellPrefix.dimension
              omega⟩
            let M := cutoffABKModel P hP ν
            let m := Q.scale - (l : ℤ)
            let E := fun ω => HomogenizationErrorOnCube Q v .infinity (.finite 2)
              (Cutoff.coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix (Annealed.sigmaBar M m : ℝ))
            eLpNorm E (ENNReal.ofReal p) (Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * Real.sqrt γ)) := by
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  obtain ⟨C, hC, htile⟩ := cutoff_defect_tiling hu₀ huv hv
  obtain ⟨g₁, hg₁, hg₁s, htail⟩ := cutoff_own_scale_defect_tail d cstar hcstar
  obtain ⟨g₂, hg₂, _, hnorm⟩ := cutoff_own_scale_defect_norm d cstar hcstar
  let g := min g₁ g₂
  refine ⟨g, lt_min hg₁ hg₂, (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hg₁s,
    ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, htail⟩ := htail (t / C) (div_pos ht hC)
    refine ⟨b, hb, ?_⟩
    intro γ hγ hγg P hP Q l ν M m E
    let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
    let X := fun W => Observable.cutoffHomogenizationError M m ⟨u, hu₀⟩ ∘
      Cutoff.translateCutoffSample (triadicCubeShift W)
    have hdom := large_defect_finite_tiling M Q l u v C hC (htile Q l) hu₀
    have he := htail γ hγ (hγg.trans (min_le_left _ _)) P hP m ν u hu (huv.le.trans hv)
    refine (cutoff_max_tail (A := 2 * Real.exp 1 * Real.exp (-b / γ)) hC X hdom ?_).trans_eq (by ring)
    intro W _
    let τ := Cutoff.translateCutoffSample (triadicCubeShift W)
    have hτ := Cutoff.map_translateCutoffSample_cutoffSampleLaw M (triadicCubeShift W)
    have hmeas : MeasurableSet {ω | t / C < Observable.cutoffHomogenizationError M m ⟨u, hu₀⟩ ω} :=
      measurableSet_lt measurable_const (Observable.measurable_cutoffHomogenizationError M m _)
    change (Cutoff.cutoffSampleLaw M).toMeasure.real
      (τ ⁻¹' {ω | t / C < Observable.cutoffHomogenizationError M m ⟨u, hu₀⟩ ω}) ≤ _
    rw [← map_measureReal_apply (Cutoff.measurable_translateCutoffSample _) hmeas, hτ]
    exact he
  · intro p hp l
    obtain ⟨B, hB, hnorm⟩ := hnorm p hp
    refine ⟨C * ((3 : ℝ) ^ (d * l) * B), by positivity, ?_⟩
    intro γ hγ hγg P hP Q ν M m E
    let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
    let X := fun W => Observable.cutoffHomogenizationError M m ⟨u, hu₀⟩ ∘
      Cutoff.translateCutoffSample (triadicCubeShift W)
    have hdom := large_defect_finite_tiling M Q l u v C hC (htile Q l) hu₀
    have he := hnorm γ hγ (hγg.trans (min_le_right _ _)) P hP m ν u hu (huv.le.trans hv)
    have hE := large_defect_aestronglyMeasurable M Q m (hu₀.trans huv)
    have hE₀ (ω : Cutoff.CutoffSample d) : 0 ≤ E ω := by
      let S := Annealed.sigmaBar M m
      let τ := Cutoff.translateCutoffSample (triadicCubeShift Q)
      change 0 ≤ Book.Ch02.HomogenizationErrorOnCube Q v .infinity (.finite 2) _ (scalarMatrix S.1)
      rw [homogenizationErrorOnCube_translateCutoffSample M m Q]
      have h := Observable.cutoffHomogenizationErrorRaw_nonneg M m Q.scale (hu₀.trans huv) S (τ ω)
      rw [Observable.cutoffHomogenizationErrorRaw_characterization] at h
      exact h
    refine (cutoff_max_norm (A := B * Real.sqrt γ) hC hp
      hE hE₀ X (fun W ω => Observable.cutoffHomogenizationError_nonneg M m _
        (Cutoff.translateCutoffSample (triadicCubeShift W) ω)) hdom ?_).trans_eq ?_
    · intro W _
      change eLpNorm (_ ∘ _) _ _ ≤ _
      rw [eLpNorm_comp_measurePreserving
        (Observable.measurable_cutoffHomogenizationError M m ⟨u, hu₀⟩).aestronglyMeasurable
        ⟨Cutoff.measurable_translateCutoffSample _, Cutoff.map_translateCutoffSample_cutoffSampleLaw M _⟩]
      exact he
    · congr 1
      ring

end SpontaneousStochasticity.Composite
