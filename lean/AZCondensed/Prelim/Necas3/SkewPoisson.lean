module

public import AZCondensed.Prelim.Necas3.Pairing
public import AZCondensed.Prelim.Necas2.SkewBands
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas3.SkewSum
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Prelim.Necas2.SkewConvergence
import Algsuperdiff.Section5.Support.CubeCarrier
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # The mixed fractional bound for the skew-forced Poisson equation. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open Algsuperdiff.Section4.Support (normalizedL2On)
open Algsuperdiff.Section5.Support (isOpenBoundedConvexDomain_cubeSetAt)
open DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology

namespace AZCondensed.Necas

open AZCondensed.Prelim

variable {d : ℕ}

private theorem normalized_besov_ne_top (z : Vec d) (k : ℤ)
    (F : Vec d → Vec d) (hF : MemVectorL2 (cube z k) F) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(k : ℝ) / 4)) * besovNegNorm (1 / 4) z k F ≠ ∞ := by
  obtain ⟨C, _, hC⟩ := besovNegNorm_sub_le_l2 d
  have hn := hC z k F 0 hF (by exact MemLp.zero)
  rw [sub_zero] at hn
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn

private theorem poisson_budget_ne_top (z : Vec d) (k L : ℤ) (hL : L ≤ k)
    (F : Vec d → Vec d) (hF : MemVectorL2 (cube z k) F) :
    poissonBesovBudget z k L F ≠ ∞ := by
  unfold poissonBesovBudget descendantsENNAverage
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
  refine ENNReal.mul_ne_top (by
    simpa using (descendantsAtDepth_nonempty (originCube d k) (k - L).toNat).ne_empty)
    (ENNReal.sum_ne_top.2 fun R hR ↦ ?_)
  have hs := scale_eq_sub_of_mem_descendantsAtDepth hR
  change R.scale = k - (↑(k - L).toNat : ℤ) at hs
  have hs' : R.scale = L := by omega
  have hU : translateSet z (openCubeSet R) = cube (triadicCubeShift R + z) L := by
    change translateSet z (openCubeSet R) =
      Algsuperdiff.Section5.Support.cubeSetAt (triadicCubeShift R + z) L
    rw [Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet, ← hs', ← translateSet_translateSet,
      ← openCubeSet_eq_translateSet_originCube_of_triadicCube]
  have hsub : cube (triadicCubeShift R + z) L ⊆ cube z k := by
    rw [← hU, show cube z k = translateSet z (openCubeSet (originCube d k)) from
      Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet z k]
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, openCubeSet_subset_of_mem_descendantsAtDepth hR hx, rfl⟩
  exact ENNReal.pow_ne_top (normalized_besov_ne_top _ _ F
    (hF.mono_measure (Measure.restrict_mono_set _ hsub)))

private theorem memLp_top_of_lipschitz_on_cube (z : Vec d) (k : ℤ)
    {f : Vec d → ℝ} {M : ℝ≥0} (hf : LipschitzOnWith M f (cube z k)) :
    MemLp f ⊤ (volumeMeasureOn (cube z k)) := by
  let U := cube z k
  have hU : IsOpenBoundedConvexDomain U := isOpenBoundedConvexDomain_cubeSetAt z k
  obtain ⟨g, hg, he⟩ := hf.extend_real
  obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have ha := ae_restrict_mem (μ := volume) hU.isOpen.measurableSet
  exact MemLp.ae_eq (ha.mono fun _ hx ↦ (he hx).symm)
    (memLp_top_of_bound hg.continuous.aestronglyMeasurable C
      (ha.mono fun x hx ↦ hC x (subset_closure hx)))

private theorem skew_band_scaled_bound (j L : ℤ) (hj : j ≤ L) {C M B G X Y : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (htop : j = L → X ≤ M * G)
    (hlow : j < L → X ≤ C * B * ((3 : ℝ) ^ (j + 1) * G))
    (hY : Y ≤ C * B * G) :
    X + (3 : ℝ) ^ j * Y ≤ 4 * (1 + C) * (M + (3 : ℝ) ^ L * B) *
      (3 : ℝ) ^ (j - L) * G := by
  have hpow : (3 : ℝ) ^ L * (3 : ℝ) ^ (j - L) = (3 : ℝ) ^ j := by
    rw [← zpow_add₀ (by norm_num), show L + (j - L) = j by omega]
  rcases hj.eq_or_lt with heq | hj'
  · subst L
    rw [sub_self, zpow_zero, mul_one]
    have h := add_le_add (htop rfl) (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (3 : ℝ) ^ j))
    refine h.trans ?_
    have h₁ : 0 ≤ C * M * G := by positivity
    have h₂ : 0 ≤ (3 : ℝ) ^ j * B * G := by positivity
    have h₃ : 0 ≤ C * (3 : ℝ) ^ j * B * G := by positivity
    have h₄ : 0 ≤ M * G := by positivity
    nlinarith only [h₁, h₂, h₃, h₄]
  · have h := add_le_add (hlow hj') (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (3 : ℝ) ^ j))
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at h
    refine h.trans ?_
    calc
      _ = 4 * C * ((3 : ℝ) ^ L * B) * (3 : ℝ) ^ (j - L) * G := by
        linear_combination (-4 * C * B * G) * hpow
      _ ≤ _ := by gcongr <;> linarith only [hM]

private theorem skew_band_powers (j L : ℤ) :
    (3 : ℝ) ^ (((L : ℝ) - j) / 4) * (3 : ℝ) ^ (j - L) *
      (3 : ℝ) ^ (((L : ℝ) - j) / 4) = (3 : ℝ) ^ (-(1 / 2 : ℝ) * ((L : ℝ) - j)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

/-- Equation (3.10). The mixed fractional norm of the skew-forced Poisson gradient is bounded by the
negative Besov budget of the original forcing. -/
theorem exists_fracFullNorm_skew_poisson_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F →
        (∀ t : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (t.grad x)) =
            ∫ x in cube z k, vecDot (F x) (t.grad x)) →
        ∀ (K : Vec d → Mat d),
          (∀ i j, ∃ M : ℝ≥0, LipschitzOnWith M (fun x ↦ K x i j) (cube z k)) →
          (∀ x ∈ cube z k, matTranspose (K x) = -K x) →
          ∀ w : H10Function (cube z k),
            (∀ t : H10Function (cube z k),
              (∫ x in cube z k, vecDot (w.grad x) (t.grad x)) =
                ∫ x in cube z k, vecDot (matVecMul (K x) (v.grad x)) (t.grad x)) →
            let M := (eLpNormEssSup (fun x ↦ matrixOperatorNorm (K x)) (volumeMeasureOn (cube z k))).toReal
            let B := (eLpNormEssSup (fun x ↦ ‖skewMatrixDerivative K x‖) (volumeMeasureOn (cube z k))).toReal
            fracFullNorm L (cube z k) w.grad ≤
              ENNReal.ofReal (C * (M + (3 : ℝ) ^ L * B)) * poissonBesovBudget z k L F := by
  obtain ⟨A, hA, hEnergy⟩ := exists_poisson_sine_band_energy d
  obtain ⟨C, hC, hSkew⟩ := exists_skew_poisson_band_bounds d
  obtain ⟨D, hD, hFrac⟩ := exists_fracFullNorm_gradient_le d
  let S := (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hS : 0 < S := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by norm_num)))
  refine ⟨2 * (4 * (1 + C) * D * A) * S, by positivity, ?_⟩
  intro z k L hL F v hF hv K hK hsk w hw M B
  obtain ⟨V, hV, hbands⟩ := hEnergy z k L hL F v hF hv
  have hkm (i j : Fin d) : MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn (cube z k)) := by
    obtain ⟨_, h⟩ := hK i j
    exact memLp_top_of_lipschitz_on_cube z k h
  have hex (j : {j : ℤ // j ≤ L}) := exists_poisson_divergence z k
    (fun x ↦ matVecMul (K x) ((V j).grad x))
    (memVectorL2_skew_flux hkm (V j).toH1Function.grad_memVectorL2)
  choose W hW using hex
  obtain ⟨_, _, hsum, hband⟩ := hSkew z k L hL K hK hsk v w V W hV hw hW
  let P := poissonBesovBudget z k L F
  have hP : P ≠ ∞ := poisson_budget_ne_top z k L hL F hF
  let E := M + (3 : ℝ) ^ L * B
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let a := 4 * (1 + C) * D * A * E * P.toReal
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let b (j : {j : ℤ // j ≤ L}) := a * (3 : ℝ) ^ (-(1 / 2 : ℝ) * ((L : ℝ) - j.1))
  have hb (j : {j : ℤ // j ≤ L}) : 0 ≤ b j := by dsimp [b]; positivity
  have hs : HasSum b (a * S) := (hasSum_band_geometric L (1 / 2) (by norm_num)).mul_left a
  have hvol : 0 < (volume (cube z k)).toReal := by rw [volume_cube_toReal]; positivity
  refine (fracFullNorm_grad_le_of_hasSum (ENNReal.toReal_pos_iff.mp hvol).1.ne'
    (ENNReal.toReal_pos_iff.mp hvol).2.ne L w W hsum b (a * S) hb hs ?_).trans_eq ?_
  · intro j
    obtain ⟨htop, hlow, f, H, _, hI, hH, hf⟩ := hband j
    obtain ⟨_, hval, _, he⟩ := hbands j
    let G := normalizedL2On (cube z k) (fun x ↦ euclideanNorm ((V j).grad x))
    let c := Real.sqrt (volume (cube z k)).toReal⁻¹
    have hG : G ≤ (A * (3 : ℝ) ^ (((L : ℝ) - j.1) / 4)) * P.toReal :=
      le_of_band_energy _ G (by positivity) (Real.sqrt_nonneg _) P hP he
    have hn : G = c * ‖(V j).gradToHilbertVectorL2‖ := normalizedL2_gradient_eq _
    have hl := skew_band_scaled_bound j.1 L j.2 hC.le hM hB
      (norm_nonneg (V j).gradToHilbertVectorL2) htop
      (fun hj ↦ (hlow hj).trans (mul_le_mul_of_nonneg_left (hval hj) (by positivity)))
      (hH.trans hf)
    refine (hFrac z j.1 L k j.2 hL (W j).toH1Function H hI).trans (ENNReal.ofReal_le_ofReal ?_)
    change D * _ * c * _ ≤ b j
    calc
      _ ≤ D * (3 : ℝ) ^ (((L : ℝ) - j.1) / 4) * c *
          (4 * (1 + C) * E * (3 : ℝ) ^ (j.1 - L) * ‖(V j).gradToHilbertVectorL2‖) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = D * (3 : ℝ) ^ (((L : ℝ) - j.1) / 4) *
          (4 * (1 + C) * E * (3 : ℝ) ^ (j.1 - L)) * G := by rw [hn]; ring
      _ ≤ D * (3 : ℝ) ^ (((L : ℝ) - j.1) / 4) *
          (4 * (1 + C) * E * (3 : ℝ) ^ (j.1 - L)) *
          ((A * (3 : ℝ) ^ (((L : ℝ) - j.1) / 4)) * P.toReal) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = b j := by
        dsimp only [b, a]
        rw [← skew_band_powers j.1 L]
        ring
  · change ENNReal.ofReal (2 * (a * S)) =
      ENNReal.ofReal (2 * (4 * (1 + C) * D * A) * S * E) * P
    rw [← ENNReal.ofReal_toReal hP, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [a]
    ring

end AZCondensed.Necas
