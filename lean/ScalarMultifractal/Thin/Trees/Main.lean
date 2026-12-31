module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import MatrixChaos.Frozen.exists_isSlBrownian
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.SigmaOne.Rate.Minimum
import ScalarMultifractal.Thin.Block.Parameters
import ScalarMultifractal.Thin.Trees.Near

/-! # Infinite trees (Lemma 9.9)

Source: `sections/09-thin.tex:88-113`. The statement: in the vector case with the slopes `(e_a)_a` and the
rate `J`, in the scalar case with one slope `ξ` and the rate `J_e`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

variable {d : ℕ}

open Thin.Block in
private theorem quadForm_single (A : Mat d) :
    quadForm (fun a : Fin d ↦ (Pi.single a 1 : Vec d)) A = Matrix.trace A := by
  simp [quadForm, vecDot, matVecMul, Matrix.trace, Pi.single_apply]

open Thin.Block in
private theorem slopeSq_single_pos [NeZero d] : 0 < slopeSq fun a : Fin d ↦ (Pi.single a 1 : Vec d) := by
  have h : slopeSq (fun a : Fin d ↦ (Pi.single a 1 : Vec d)) = d := by
    simp [slopeSq, vecNormSq, vecDot, Pi.single_apply]
  rw [h]
  exact Nat.cast_pos.2 (NeZero.pos d)

private theorem sigmaOneRate_nonneg [NeZero d] (hd : 2 ≤ d) {x : ℝ} (hx : -1 ≤ x) :
    0 ≤ sigmaOneRate hd x hx := by
  obtain ⟨z, -, -, h⟩ := SigmaOne.Rate.exists_sigmaOneRate_eq hd hx
  rw [h]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (mul_nonneg zero_le_two (SigmaOne.Rate.rateVar_pos hd).le)

/-- The choice of `θ` in the vector case. -/
private theorem exists_theta_vector [NeZero d] (hd : 2 ≤ d) {v0 x₀ : ℝ} (hv0 : 0 < v0) (hx₀ : -1 < x₀) :
    ∃ θ : ℝ, 0 < θ ∧ -1 ≤ x₀ - 4 * θ ∧ ∀ (y : ℝ) (hy : -1 ≤ y), |y - x₀| ≤ 4 * θ →
      |sigmaOneRate hd y hy - sigmaOneRate hd x₀ hx₀.le| < v0 / 8 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (SigmaOne.Rate.continuous_sigmaOneRate hd)
    ⟨x₀, hx₀.le⟩ (v0 / 8) (by positivity)
  refine ⟨min (δ / 5) ((x₀ + 1) / 5), lt_min (by positivity) (by linarith), ?_, fun y hy hyx ↦ ?_⟩
  · linarith only [min_le_right (δ / 5) ((x₀ + 1) / 5), hx₀]
  · have h1 := h ⟨y, hy⟩ (by
      rw [Subtype.dist_eq, Real.dist_eq]
      linarith only [min_le_left (δ / 5) ((x₀ + 1) / 5), hδ, hyx])
    rwa [Real.dist_eq] at h1

/-- The choice of `θ` in the scalar case. -/
private theorem exists_theta_scalar (c xs : ℝ) {v0 : ℝ} (x₀ : ℝ) (hv0 : 0 < v0) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ y : ℝ, |y - x₀| ≤ 4 * θ →
      |c * (y - xs) ^ 2 - c * (x₀ - xs) ^ 2| < v0 / 8 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (show Continuous fun y : ℝ ↦ c * (y - xs) ^ 2 by fun_prop)
    x₀ (v0 / 8) (by positivity)
  refine ⟨δ / 5, by positivity, fun y hyx ↦ ?_⟩
  have h1 := h y (by rw [Real.dist_eq]; linarith only [hδ, hyx])
  rwa [Real.dist_eq] at h1

/-- Lemma 9.9 (infinite trees, `09-thin.tex:101–114`). For a compact `X ⊂ ℝ` and `v₀ > 0`, `γ₅` is an
existential constant of the data, `X`, `v₀`. For every `γ ≤ γ₅`, every law and every energy measure: in the
vector case (`μ = τ`, `X ⊂ (−1, ∞)`, `J_X = J`) almost surely on `{τ(A_*) > 0}`, and in the scalar case
(`μ = μ_ξ` for a fixed unit `ξ`, `J_X = J_e`) almost surely on `{μ_ξ(A_*) > 0}`, for every `x ∈ X` there are
integers `M, B ≥ 1`, `b ≥ 0`, numbers `K, C_tr ≥ 1` with `log B/(M log 3) ≥ d − γ(J_X(x) + 2v₀)`, a cell
`R = 3^r z_R + □_r` with `closure R ⊆ A_*` and `μ(R) > 0`, and finite sets `𝒯_g` of cells of scale `r − gM` in
`R` (indices), `𝒯₀ = {R}`, such that each `P ∈ 𝒯_g` contains exactly `B` cells of `𝒯_{g+1}` and, for all `g`
and `P ∈ 𝒯_g`, `C_tr⁻¹ μ(R) 3^{−(d−γx)gM} ≤ μ(P) ≤ C_tr μ(R) 3^{−(d−γx)gM}` and
`μ(3^{b+2}P) ≤ 3^{d(b+2)} K μ(P)`. -/
theorem infinite_trees (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let xs : ℝ := -(2 / ((d : ℝ) + 2))
    ∀ X : Set ℝ, IsCompact X → ∀ v0 : ℝ, 0 < v0 →
    ∃ γ5 : ℝ, 0 < γ5 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ5 →
      let tree : Measure (Vec d) → ℝ → ℝ → Prop := fun ν x Jx ↦
        ∃ (Mb B b : ℕ) (K Ctr : ℝ), 1 ≤ Mb ∧ 1 ≤ B ∧ 1 ≤ K ∧ 1 ≤ Ctr ∧
          (d : ℝ) - γ * (Jx + 2 * v0) ≤ Real.log B / (Mb * Real.log 3) ∧
          ∃ (r : ℤ) (zR : Fin d → ℤ) (Tr : ℕ → Finset (Fin d → ℤ)),
            closure (cube (latticePt r zR) r) ⊆ cube 0 (-2) ∧ 0 < ν (cube (latticePt r zR) r) ∧
            Tr 0 = {zR} ∧
            (∀ (g : ℕ), ∀ y ∈ Tr g, cube (latticePt (r - g * Mb) y) (r - g * Mb) ⊆
              cube (latticePt r zR) r) ∧
            (∀ (g : ℕ), ∀ y ∈ Tr g, {y' | y' ∈ Tr (g + 1) ∧
              cube (latticePt (r - (g + 1) * Mb) y') (r - (g + 1) * Mb) ⊆
                cube (latticePt (r - g * Mb) y) (r - g * Mb)}.ncard = B) ∧
            (∀ (g : ℕ), ∀ y' ∈ Tr (g + 1), ∃ y ∈ Tr g,
              cube (latticePt (r - (g + 1) * Mb) y') (r - (g + 1) * Mb) ⊆
                cube (latticePt (r - g * Mb) y) (r - g * Mb)) ∧
            ∀ (g : ℕ), ∀ y ∈ Tr g,
              ENNReal.ofReal (Ctr⁻¹ * (3 : ℝ) ^ (-(((d : ℝ) - γ * x) * g * Mb))) *
                  ν (cube (latticePt r zR) r) ≤ ν (cube (latticePt (r - g * Mb) y) (r - g * Mb)) ∧
              ν (cube (latticePt (r - g * Mb) y) (r - g * Mb)) ≤
                ENNReal.ofReal (Ctr * (3 : ℝ) ^ (-(((d : ℝ) - γ * x) * g * Mb))) *
                  ν (cube (latticePt r zR) r) ∧
              ν (cube (latticePt (r - g * Mb) y) (r - g * Mb + b + 2)) ≤
                ENNReal.ofReal ((3 : ℝ) ^ (d * (b + 2)) * K) *
                  ν (cube (latticePt (r - g * Mb) y) (r - g * Mb))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ hX : X ⊆ Set.Ioi (-1), ∀ᵐ ω ∂M.P.toMeasure,
          ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < traceMeasure (μ ω) hA (cube 0 (-2)) → ∀ (x : ℝ) (hx : x ∈ X),
            tree (traceMeasure (μ ω) hA) x
              (sigmaOneRate (d := d) hd x (le_of_lt (Set.mem_Ioi.mp (hX hx))))) ∧
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ᵐ ω ∂M.P.toMeasure,
          0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) → ∀ x ∈ X,
            tree (slopeEnergyMeasure ξ (μ ω)) x (((d : ℝ) + 2) / 8 * (x - xs) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  -- the bounds do not depend on `κ`
  have _ := hκ
  intro xs X hX v0 hv0
  obtain ⟨Ω₀, _, P₀, G₀, _, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  -- the vector case
  let J (x : ℝ) : ℝ := if h : -1 ≤ x then sigmaOneRate hd x h else 0
  have hJ {x : ℝ} (h : -1 ≤ x) : J x = sigmaOneRate hd x h := dite_eq_left h
  obtain ⟨X', hX', hX'1, hXX'⟩ : ∃ X' : Set ℝ, IsCompact X' ∧ X' ⊆ Set.Ioi (-1) ∧
      (X ⊆ Set.Ioi (-1) → X' = X) := by
    by_cases h : X ⊆ Set.Ioi (-1)
    · exact ⟨X, hX, h, fun _ ↦ rfl⟩
    · exact ⟨∅, isCompact_empty, Set.empty_subset _, fun h' ↦ absurd h' h⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := Thin.Trees.exists_ae_hasTree (Fin d) d hd cstar hcstar hX' (J := J) hv0 Ω₀ P₀
    G₀ hG₀ fun x₀ hx₀ ↦ by
      have hx1 : -1 < x₀ := hX'1 hx₀
      obtain ⟨θ, hθ, hm, hθJ⟩ := exists_theta_vector hd hv0 hx1
      have hp : -1 ≤ x₀ + 4 * θ := by linarith
      have hJ0 := sigmaOneRate_nonneg hd hx1.le
      rw [hJ hx1.le]
      refine ⟨hJ0, θ, hθ, fun x hx hxx ↦ ?_, Thin.Block.eventually_band_vector hd hG₀ hθ hv0 hx1.le hm hp
        ?_ ?_⟩
      · have hx' : -1 ≤ x := le_of_lt (hX'1 hx)
        have h := (abs_lt.1 (hθJ x hx' (by linarith))).1
        rw [hJ hx']
        linarith
      · have h := (abs_lt.1 (hθJ (x₀ - 4 * θ) hm (by rw [abs_le]; constructor <;> linarith))).2
        linarith
      · have h := (abs_lt.1 (hθJ (x₀ + 4 * θ) hp (by rw [abs_le]; constructor <;> linarith))).2
        linarith
  -- the scalar case
  obtain ⟨γ₂, hγ₂, H₂⟩ := Thin.Trees.exists_ae_hasTree Unit d hd cstar hcstar hX
    (J := fun x ↦ ((d : ℝ) + 2) / 8 * (x - xs) ^ 2) hv0 Ω₀ P₀ G₀ hG₀ fun x₀ hx₀ ↦ by
      obtain ⟨θ, hθ, hθJ⟩ := exists_theta_scalar (((d : ℝ) + 2) / 8) xs x₀ hv0
      refine ⟨by positivity, θ, hθ, fun x hx hxx ↦ ?_, Thin.Block.eventually_band_scalar hd hG₀ hθ hv0 ?_ ?_⟩
      · have h := (abs_lt.1 (hθJ x (by linarith))).1
        linarith
      · have h := (abs_lt.1 (hθJ (x₀ - 4 * θ) (by rw [abs_le]; constructor <;> linarith))).2
        linarith
      · have h := (abs_lt.1 (hθJ (x₀ + 4 * θ) (by rw [abs_le]; constructor <;> linarith))).2
        linarith
  obtain ⟨γ₃, hγ₃, H₃⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle ↦ ?_⟩
  intro tree M hM hR μ hμ
  have hfaces := H₃ γ hγ (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM hR μ hμ
  have hpsd : ∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef :=
    hfaces.mono fun ω hω ↦ hω.1
  refine ⟨fun hX1 ↦ ?_, fun ξ hξ ↦ ?_⟩
  · filter_upwards [hfaces, H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hR μ hμ hpsd
      (fun a : Fin d ↦ Pi.single a 1) slopeSq_single_pos fun A _ ↦ (quadForm_single A).le] with ω ⟨hA, hF⟩ hω
    refine ⟨hA, fun hpos x hx ↦ ?_⟩
    have h := hω (traceMeasure (μ ω) hA) (fun E hE ↦ by
      rw [quadForm_single]
      exact energyMeasureOf_apply none hA hE) (hF none).2.1 hpos x (by rwa [hXX' hX1])
    rw [hJ (le_of_lt (hX1 hx))] at h
    exact h
  · have hξ1 : Thin.Block.slopeSq (fun _ : Unit ↦ ξ) = 1 := by
      simp [Thin.Block.slopeSq, ← vecNorm_sq_eq_vecNormSq, hξ]
    have hq (A : Mat d) : Thin.Block.quadForm (fun _ : Unit ↦ ξ) A = vecDot ξ (matVecMul A ξ) := by
      simp [Thin.Block.quadForm]
    filter_upwards [hfaces, H₂ γ hγ (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) M hM hR μ hμ
      hpsd (fun _ ↦ ξ) (by rw [hξ1]; exact one_pos) fun A hA ↦ by
        rw [hq]
        exact (QuenchedIntermittency.Zero.qizero_quad_bounds hA hξ).2] with ω ⟨hA, hF⟩ hω hpos x hx
    exact hω (slopeEnergyMeasure ξ (μ ω)) (fun E hE ↦ by
      rw [hq]
      exact energyMeasureOf_apply (some ⟨ξ, hξ⟩) hA hE) (hF (some ⟨ξ, hξ⟩)).2.1 hpos x hx

end ScalarMultifractal
