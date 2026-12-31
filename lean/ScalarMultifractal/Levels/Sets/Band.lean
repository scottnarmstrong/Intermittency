module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Levels.Sets.Realization
import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.Convex.Continuous
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.ExactDimension.Restriction
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Levels.Sets.LevelTree
import ScalarMultifractal.Levels.Sets.Orders
import ScalarMultifractal.Levels.Upper.Covering

/-!
# Level sets at every supergradient and in the quadratic band

Source: `sections/07-levels.tex:140-164` and `188` (proofs of Theorem 3.7, Corollary 3.8 and Proposition 7.7).
The lower bounds come from the tree of cells, the upper bounds from Lemma 7.2. In the band the pressure `T` is
within `C γ/h` of the parabola `T₀`, so the infimum of `b t - T(b)` is attained at an interior order. The
hypothesis `hpar` is the almost sure assertion of Proposition 7.5.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Levels.Sets

open Parent

private theorem subset_of_eq_or_eq (d : ℕ) {V : Set (Vec d)} (h : V = cube 0 0 ∨ V = cube 0 (-2)) :
    V ⊆ cube 0 0 ∧ cube 0 (-2) ⊆ V := by
  have h0 := cube_sub_two_subset (0 : Vec d) 0
  rcases h with rfl | rfl
  · exact ⟨subset_rfl, h0⟩
  · exact ⟨h0, subset_rfl⟩

section

variable (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
  (hκ : 2 / 3 < κ ∧ κ < 1)
  (hpar : haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ConcaveOn ℝ (Set.Icc ((q0 + 1 / 2) / 2) ((2 * q1 + 1) / 2)) T ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ H : ℝ, (d : ℝ) + 2 + (⨆ b : Set.Ioo q0 q1, |derivWithin T (Set.Ioi (b : ℝ)) b - d|) < H →
        ∀ b ∈ Set.Ioo q0 q1, DifferentiableAt ℝ T b → ∀ η : ℝ, 0 < η →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℕ in atTop, ∀ z : Fin d → ℤ, latticePt (-(m : ℤ)) z ∈ K →
          ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            Eligible H (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) z) m →
              HasChildren (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) z) m
                (b * deriv T b - T b - η) (deriv T b) η (doublingConst d))

include hd hcstar hκ hpar

/-- The two bounds of Theorem 3.7 before the infimum is taken: the upper bounds at every order of
`[q₀, q₁]`, and the lower bound at every supergradient. -/
theorem level_bounds_of_oneParent :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ConcaveOn ℝ (Set.Icc ((q0 + 1 / 2) / 2) ((2 * q1 + 1) / 2)) T ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ (V : Set (Vec d)) (hV : IsOpen V), V ⊆ cube 0 0 →
            (∀ t : ℝ, ∀ b ∈ Set.Icc q0 q1,
              hausdorffDim {x | x ∈ V ∧ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
                ((b * t - T b : ℝ) : EReal) ∧
              packingDim {x | x ∈ V ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
                ((b * t - T b : ℝ) : EReal)) ∧
            (0 < energyMeasureOf s (μ ω) hA V → ∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ,
              derivWithin T (Set.Ioi b) b ≤ t → t ≤ derivWithin T (Set.Iio b) b →
              ((b * t - T b : ℝ) : EReal) ≤
                hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV)) := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 h0 h01 h1
  obtain ⟨γ₁, hγ₁, H₁⟩ := hpar q0 q1 h0 h01 h1
  obtain ⟨γ₂, hγ₂, H₂⟩ := covering_levels d hd cstar hcstar κ hκ (q0 + 1 / 2) (2 * q1 + 1)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₃, hγ₃, H₃⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨ξe, hval, hT, H₁⟩ := H₁ γ hγ hle.1 M hM hrot
  obtain ⟨ξe', hval', H₂⟩ := H₂ γ hγ hle.2.1 M hM hrot
  refine ⟨ξe, hval, hT, fun μ hμ ↦ ?_⟩
  have h := ae_exists_measure_exactLevelSet hT (by linarith) (by linarith)
    (H := (d : ℝ) + 2 + (⨆ b : Set.Ioo q0 q1, |derivWithin (fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b))
      (Set.Ioi (b : ℝ)) b - d|) + 1) (by linarith)
    fun K hK hKD b hb hb' η hη ↦ H₁ K hK hKD _ (by linarith) b hb hb' η hη μ hμ
  filter_upwards [h, H₂ μ hμ, H₃ γ hγ hle.2.2 M hM hrot μ hμ] with ω a₁ ⟨hA, a₂, _⟩ ⟨_, a₃⟩
  refine ⟨hA, fun s V hV hVD ↦ ⟨fun t b hb ↦ ?_, fun hpos b hb t ht₁ ht₂ ↦ ?_⟩⟩
  · have e : ξe (2 * b) = ξe' (2 * b) :=
      (hval' (2 * b) ⟨by linarith [hb.1], by linarith [hb.2]⟩).2 _
        (hval (2 * b) ⟨by linarith [hb.1], by linarith [hb.2]⟩).1
    simp only [e]
    exact a₂ s V hV hVD t b ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · obtain ⟨ϖ, Λ, hΛ, hϖ, hsub, hball⟩ :=
      a₁ hA s inferInstance (a₃ s).2.1 V hV hVD hpos b hb t ht₁ ht₂
    exact le_hausdorffDim_of_measure hΛ hϖ hsub hball

/-- Theorem 3.7, from the almost sure assertion of Proposition 7.5. -/
theorem levels_supergradient_of_oneParent :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (2 * q0) (2 * q1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        let F : ℝ → ℝ := fun t ↦ ⨅ b : Set.Icc q0 q1, ((b : ℝ) * t - T b)
        (∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t →
          t ≤ derivWithin T (Set.Iio b) b → F t = b * t - T b) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ (V : Set (Vec d)) (hV : IsOpen V), (V = cube 0 0 ∨ V = cube 0 (-2)) →
            0 < energyMeasureOf s (μ ω) hA V →
            ∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t →
              t ≤ derivWithin T (Set.Iio b) b →
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) = (F t : EReal) ∧
              packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) = (F t : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 h0 h01 h1
  obtain ⟨γ₀, hγ₀, H⟩ := level_bounds_of_oneParent d hd cstar hcstar κ hκ hpar q0 q1 h0 h01 h1
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot ↦ ?_⟩
  obtain ⟨ξe, hval, hT, H⟩ := H γ hγ hle M hM hrot
  have hF (b : ℝ) (hb : b ∈ Set.Ioo q0 q1) (t : ℝ) := iInf_eq_of_supergradient hT (b := b) (t := t)
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (Set.Icc_subset_Icc (by linarith) (by linarith))
    (Set.Ioo_subset_Icc_self hb)
  refine ⟨ξe, fun p hp ↦ hval p ⟨by linarith [hp.1], by linarith [hp.2]⟩, hF, fun μ hμ ↦ ?_⟩
  filter_upwards [H μ hμ] with ω ⟨hA, hω⟩
  refine ⟨hA, fun s V hV hVc hpos b hb t ht₁ ht₂ ↦ ?_⟩
  have hVD : V ⊆ cube 0 0 := (subset_of_eq_or_eq d hVc).1
  obtain ⟨g₁, g₂⟩ := hω s V hV hVD
  rw [hF b hb t ht₁ ht₂]
  have e₁ := g₂ hpos b hb t ht₁ ht₂
  have e₂ := (packingDim_mono (show exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV ⊆
    {x | x ∈ V ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} from fun x hx ↦ ⟨hx.1, hx.2.2.le⟩)).trans
      (g₁ t b (Set.Ioo_subset_Icc_self hb)).2
  have e₃ := hausdorffDim_le_packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV)
  exact ⟨le_antisymm (e₃.trans e₂) e₁, le_antisymm e₂ (e₁.trans e₃)⟩

/-- **The quadratic band.** For `t = d - a + k a` with `k ∈ [k₀, k₁]`, `k₁ < 1`, the dimensions of the
level sets are within `C γ/h` of `F₀(t)`. -/
theorem band_bounds_of_oneParent (k₀ k₁ : ℝ) (hk₁ : k₁ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ1 C : ℝ, 0 < γ1 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let h : ℝ := blockLength κ γ
      let a : ℝ := 2 * γ / (d + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      1 ≤ h ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ (V : Set (Vec d)) (hV : IsOpen V), V ⊆ cube 0 0 → ∀ k ∈ Set.Icc k₀ k₁,
          let t : ℝ := d - a + k * a
          hausdorffDim {x | x ∈ V ∧ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
              ((F0 t + C * γ / h : ℝ) : EReal) ∧
          packingDim {x | x ∈ V ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} ≤
              ((F0 t + C * γ / h : ℝ) : EReal) ∧
          (0 < energyMeasureOf s (μ ω) hA V →
            hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) =
              packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ∧
            ((F0 t - C * γ / h : ℝ) : EReal) ≤
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV)) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  let q0 : ℝ := (1 / 2 + min 1 (1 - k₁ / 2)) / 2
  let q1 : ℝ := 2 + |k₀| / 2
  have hmin : 1 / 2 < min 1 (1 - k₁ / 2) := lt_min (by norm_num) (by linarith)
  have hq0 : 1 / 2 < q0 := by simp only [q0]; linarith
  have hq0' : q0 < min 1 (1 - k₁ / 2) := by simp only [q0]; linarith
  have hq01 : q0 < 1 := hq0'.trans_le (min_le_left _ _)
  have hqk : q0 < 1 - k₁ / 2 := hq0'.trans_le (min_le_right _ _)
  have hq1 : 1 < q1 := by simp only [q1]; linarith [abs_nonneg k₀]
  have hqk' : 1 - k₀ / 2 < q1 := by simp only [q1]; linarith [neg_abs_le k₀]
  let ε : ℝ := min (1 - k₁ / 2 - q0) (q1 - (1 - k₀ / 2))
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨γ₁, hγ₁, H₁⟩ := level_bounds_of_oneParent d hd cstar hcstar κ hκ hpar q0 q1 hq0 hq01 hq1
  obtain ⟨γ₂, C, hγ₂, hC, H₂⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (q0 + 1 / 2)
    (2 * q1 + 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₃, hγ₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 (max 1 (C * (d + 2) / ε ^ 2 + 1)) one_pos
  refine ⟨min γ₁ (min γ₂ γ₃), C, by positivity, hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  have hh := (H₃ γ hγ hle.2.2).1
  intro h a F0
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hh2 : C * (d + 2) / ε ^ 2 < h := by
    have := (le_max_right _ _).trans hh
    linarith
  refine ⟨hh1, fun M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨ξe, hval, hT, H₁⟩ := H₁ γ hγ hle.1 M hM hrot
  obtain ⟨ξe', hval', -, -, -, hA', -⟩ := H₂ γ hγ hle.2.1 M hM hrot
  have ha : 0 < a := by positivity
  set T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b) with hTdef
  -- the pressure is near the parabola
  have hnear (b : ℝ) (hb : b ∈ Set.Icc q0 q1) (k : ℝ) :
      |(b * (d - a + k * a) - T b) - (F0 (d - a + k * a) + a * (b - (1 - k / 2)) ^ 2)| ≤ C * γ / h := by
    have hb' : 2 * b ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h1 := hA' (2 * b) hb'
    rw [← (hval' _ hb').2 _ (hval _ hb').1] at h1
    refine (congrArg abs ?_).trans_le h1
    simp only [T, F0, a, growthExponent]
    field_simp
    ring
  have hmain (k : ℝ) (hk' : k ∈ Set.Icc k₀ k₁) : (1 - k / 2) ∈ Set.Icc q0 q1 ∧
      ∃ b ∈ Set.Ioo q0 q1, derivWithin T (Set.Ioi b) b ≤ d - a + k * a ∧
        d - a + k * a ≤ derivWithin T (Set.Iio b) b := by
    set t : ℝ := d - a + k * a
    have hbt : 1 - k / 2 ∈ Set.Icc q0 q1 := ⟨by linarith [hk'.2], by linarith [hk'.1]⟩
    refine ⟨hbt, ?_⟩
    have hcont : ContinuousOn (fun b ↦ b * t - T b) (Set.Icc q0 q1) := by
      have h1 := hT.continuousOn_interior
      rw [interior_Icc] at h1
      exact (by fun_prop : ContinuousOn (fun b : ℝ ↦ b * t) _).sub
        (h1.mono fun b hb ↦ ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    obtain ⟨b, hb, hbmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hbt⟩ hcont
    have hbmin' (b' : ℝ) (hb' : b' ∈ Set.Icc q0 q1) : b * t - T b ≤ b' * t - T b' := hbmin hb'
    have hgap : 2 * (C * γ / h) < a * ε ^ 2 := by
      have h0 : 0 < h := by linarith
      have h1 : C * (d + 2) < h * ε ^ 2 := (div_lt_iff₀ (by positivity)).1 hh2
      have e1 : a * ε ^ 2 = 2 * (γ * (h * ε ^ 2) / (h * (d + 2))) := by
        simp only [a]
        field_simp
      have e2 : C * γ / h = γ * (C * (d + 2)) / (h * (d + 2)) := by field_simp
      rw [e1, e2]
      gcongr
    -- the minimum is not attained at an end point
    have hend (q : ℝ) (hq : q ∈ Set.Icc q0 q1) (hd' : ε ≤ |q - (1 - k / 2)|) : b ≠ q := by
      rintro rfl
      have h1 := (abs_le.1 (hnear b hb k)).1
      have h2 := (abs_le.1 (hnear _ hbt k)).2
      have h3 := hbmin' _ hbt
      have h4 : ε ^ 2 ≤ (b - (1 - k / 2)) ^ 2 := by
        rw [← sq_abs (b - (1 - k / 2))]
        exact pow_le_pow_left₀ hε.le hd' 2
      have h5 := mul_le_mul_of_nonneg_left h4 ha.le
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
      linarith
    have hq : q0 ≤ q1 := by linarith
    have hb1 : b ≠ q0 := hend q0 ⟨le_rfl, hq⟩ (by
      rw [abs_sub_comm]
      exact ((min_le_left _ _).trans (by linarith [hk'.2])).trans (le_abs_self _))
    have hb2 : b ≠ q1 := hend q1 ⟨hq, le_rfl⟩
      (((min_le_right _ _).trans (by linarith [hk'.1])).trans (le_abs_self _))
    have hbJ : b ∈ Set.Ioo q0 q1 := ⟨hb.1.lt_of_ne' hb1, hb.2.lt_of_ne hb2⟩
    exact ⟨b, hbJ, (supergradient_iff (hT.subset (Set.Icc_subset_Icc (by linarith) (by linarith))
      (convex_Icc _ _)) hbJ).1 hbmin'⟩
  filter_upwards [H₁ μ hμ] with ω ⟨hA, hω⟩
  refine ⟨hA, fun s V hV hVD k hk' ↦ ?_⟩
  obtain ⟨hbt, b, hb, hb₁, hb₂⟩ := hmain k hk'
  obtain ⟨g₁, g₂⟩ := hω s V hV hVD
  intro t
  have hup : (1 - k / 2) * t - T (1 - k / 2) ≤ F0 t + C * γ / h := by
    have := (abs_le.1 (hnear _ hbt k)).2
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    linarith
  refine ⟨(g₁ t _ hbt).1.trans (EReal.coe_le_coe_iff.2 hup), (g₁ t _ hbt).2.trans (EReal.coe_le_coe_iff.2 hup),
    fun hpos ↦ ?_⟩
  have e₁ := g₂ hpos b hb t hb₁ hb₂
  have e₂ := (packingDim_mono (show exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV ⊆
    {x | x ∈ V ∧ upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ t} from fun x hx ↦ ⟨hx.1, hx.2.2.le⟩)).trans
      (g₁ t b (Set.Ioo_subset_Icc_self hb)).2
  refine ⟨le_antisymm (hausdorffDim_le_packingDim _) (e₂.trans e₁),
    le_trans (EReal.coe_le_coe_iff.2 ?_) e₁⟩
  have := (abs_le.1 (hnear b (Set.Ioo_subset_Icc_self hb) k)).1
  linarith [mul_nonneg ha.le (sq_nonneg (b - (1 - k / 2)))]

/-- Corollary 3.8, from the almost sure assertion of Proposition 7.5. -/
theorem levels_quadratic_band_of_oneParent :
    haveI : NeZero d := ⟨by omega⟩
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Iio 1 →
    ∃ γ1 C : ℝ, 0 < γ1 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let h : ℝ := blockLength κ γ
      let a : ℝ := 2 * γ / (d + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ (V : Set (Vec d)) (hV : IsOpen V), (V = cube 0 0 ∨ V = cube 0 (-2)) →
          0 < energyMeasureOf s (μ ω) hA V → ∀ k ∈ K,
            let t : ℝ := d - a + k * a
            hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) =
              packingDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ∧
            ((F0 t - C * γ / h : ℝ) : EReal) ≤
              hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ∧
            hausdorffDim (exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV) ≤
              ((F0 t + C * γ / h : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro K hK hK1
  obtain ⟨k₀, hk₀⟩ := hK.bddBelow
  obtain ⟨k₁, hk₁, hk₁'⟩ : ∃ k₁ < 1, ∀ k ∈ K, k ≤ k₁ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, by simp⟩
    · obtain ⟨k₁, h1, h2⟩ := hK.exists_isGreatest hne
      exact ⟨k₁, hK1 h1, h2⟩
  obtain ⟨γ₁, C, hγ₁, hC, H⟩ := band_bounds_of_oneParent d hd cstar hcstar κ hκ hpar k₀ k₁ hk₁
  refine ⟨γ₁, C, hγ₁, hC, fun γ hγ hle ↦ ?_⟩
  intro h a F0 M hM hrot μ hμ
  filter_upwards [(H γ hγ hle).2 M hM hrot μ hμ] with ω ⟨hA, hω⟩
  refine ⟨hA, fun s V hV hVc hpos k hk ↦ ?_⟩
  obtain ⟨g₁, -, g₂⟩ := hω s V hV (subset_of_eq_or_eq d hVc).1 k ⟨hk₀ hk, hk₁' k hk⟩
  refine ⟨(g₂ hpos).1, (g₂ hpos).2, le_trans (hausdorffDim_mono ?_) g₁⟩
  exact fun x hx ↦ ⟨hx.1, hx.2.1.le⟩

/-- Proposition 7.7, from the almost sure assertion of Proposition 7.5. -/
theorem cumulative_levels_of_oneParent :
    haveI : NeZero d := ⟨by omega⟩
    ∀ KL KR : ℝ, 0 ≤ KL → 0 ≤ KR → KR < 1 →
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let w : ℝ := γ * h ^ (-(1 / 2 : ℝ))
      let a : ℝ := 2 * γ / (d + 2)
      let F0 : ℝ → ℝ := fun α ↦ d - (d + a - α) ^ 2 / (4 * a)
      let near : EReal → ℝ → Prop := fun D x ↦
        ((x - C * w : ℝ) : EReal) ≤ D ∧ D ≤ ((x + C * w : ℝ) : EReal)
      let cum : Measure (Vec d) → Prop := fun ν ↦
        ∀ V : Set (Vec d), (V = cube 0 0 ∨ V = cube 0 (-2)) →
        ∀ t ∈ Set.Icc ((d : ℝ) - a - KL * a) (d - a + KR * a),
          near (hausdorffDim {x | x ∈ V ∧ lowerLocalDim ν x ≤ t}) (F0 t) ∧
          near (packingDim {x | x ∈ V ∧ upperLocalDim ν x ≤ t}) (F0 t) ∧
          near (hausdorffDim {x | x ∈ V ∧ ((t - C * w : ℝ) : EReal) ≤ lowerLocalDim ν x ∧
            lowerLocalDim ν x ≤ upperLocalDim ν x ∧ upperLocalDim ν x ≤ t}) (F0 t) ∧
          near (packingDim {x | x ∈ V ∧ ((t - C * w : ℝ) : EReal) ≤ lowerLocalDim ν x ∧
            lowerLocalDim ν x ≤ upperLocalDim ν x ∧ upperLocalDim ν x ≤ t}) (F0 t)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
            cum (slopeEnergyMeasure ξ (μ ω)) ∧ cum (traceMeasure (μ ω) hA)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < traceMeasure (μ ω) hA (cube 0 (-2)) → cum (traceMeasure (μ ω) hA) := by
  have : NeZero d := ⟨by omega⟩
  intro KL KR _ _ hKR
  obtain ⟨γ₁, C, hγ₁, hC, H⟩ := band_bounds_of_oneParent d hd cstar hcstar κ hκ hpar (-KL) KR hKR
  refine ⟨γ₁, C, hγ₁, hC, fun γ hγ hle ↦ ?_⟩
  intro h w a F0 near cum M hM hrot μ hμ
  obtain ⟨hh, H⟩ := H γ hγ hle
  have ha : 0 < a := by positivity
  have hw0 : 0 ≤ C * w := by
    have : 0 ≤ h := by linarith
    positivity
  have hw : C * γ / h ≤ C * w := by
    have h1 : h⁻¹ ≤ h ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
    rw [mul_div_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hγ.le) hC.le
  have key : ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) → cum (energyMeasureOf s (μ ω) hA) := by
    filter_upwards [H M hM hrot μ hμ] with ω ⟨hA, hω⟩
    refine ⟨hA, fun s hpos V hVc t ht ↦ ?_⟩
    obtain ⟨hVD, hVA⟩ := subset_of_eq_or_eq d hVc
    have hV : IsOpen V := by rcases hVc with rfl | rfl <;> exact (cube_isDomain _ _).1
    obtain ⟨k, hk, rfl⟩ : ∃ k ∈ Set.Icc (-KL) KR, t = d - a + k * a :=
      ⟨(t - (d - a)) / a, ⟨(le_div_iff₀ ha).2 (by linarith [ht.1]), (div_le_iff₀ ha).2 (by linarith [ht.2])⟩,
        by rw [div_mul_cancel₀ _ ha.ne']; ring⟩
    obtain ⟨g₁, g₂, g₃⟩ := hω s V hV hVD k hk
    set t : ℝ := d - a + k * a
    obtain ⟨e₁, e₂⟩ := g₃ (hpos.trans_le (measure_mono hVA))
    set ν := energyMeasureOf s (μ ω) hA
    have hup : ((F0 t + C * γ / h : ℝ) : EReal) ≤ ((F0 t + C * w : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (by linarith)
    have e₃ : ((F0 t - C * γ / h : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet ν t V hV) := e₂
    have hlow : ((F0 t - C * w : ℝ) : EReal) ≤ hausdorffDim (exactLevelSet ν t V hV) :=
      (EReal.coe_le_coe_iff.2 (by linarith)).trans e₃
    have hlow' : ((F0 t - C * w : ℝ) : EReal) ≤ packingDim (exactLevelSet ν t V hV) := e₁ ▸ hlow
    have hband : exactLevelSet ν t V hV ⊆ {x | x ∈ V ∧ ((t - C * w : ℝ) : EReal) ≤ lowerLocalDim ν x ∧
        lowerLocalDim ν x ≤ upperLocalDim ν x ∧ upperLocalDim ν x ≤ t} := fun x hx ↦
      ⟨hx.1, (EReal.coe_le_coe_iff.2 (by linarith)).trans hx.2.1.ge, (hx.2.1.trans hx.2.2.symm).le, hx.2.2.le⟩
    refine ⟨⟨hlow.trans (hausdorffDim_mono ?_), g₁.trans hup⟩, ⟨hlow'.trans (packingDim_mono ?_), g₂.trans hup⟩,
      ⟨hlow.trans (hausdorffDim_mono hband), (hausdorffDim_mono ?_).trans (g₁.trans hup)⟩,
      ⟨hlow'.trans (packingDim_mono hband), (packingDim_mono ?_).trans (g₂.trans hup)⟩⟩
    · exact fun x hx ↦ ⟨hx.1, hx.2.1.le⟩
    · exact fun x hx ↦ ⟨hx.1, hx.2.2.le⟩
    · exact fun x hx ↦ ⟨hx.1, hx.2.2.1.trans hx.2.2.2⟩
    · exact fun x hx ↦ ⟨hx.1, hx.2.2.2⟩
  refine ⟨fun ξ hξ ↦ ?_, ?_⟩
  · filter_upwards [key] with ω ⟨hA, hω⟩
    exact ⟨hA, fun hpos ↦ ⟨hω (some ⟨ξ, hξ⟩) hpos,
      hω none (hpos.trans_le (Dimension.Measures.slopeEnergyMeasure_le_traceMeasure hA hξ _))⟩⟩
  · filter_upwards [key] with ω ⟨hA, hω⟩
    exact ⟨hA, fun hpos ↦ hω none hpos⟩

end

end ScalarMultifractal.Levels.Sets
