module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Bridge.Diffusivity
import IntermittentField.Inviscid.Cell.Cover
import ScalarMultifractal.WeightedRecursion.Averages
import SpontaneousStochasticity.CutoffRegularity.Regularity

/-!
# Energy on small cubes with a load

*The multifractal structure*, the display of the paragraph "The event" in the proof of Lemma
13.5(a), `sections/14-forced.tex:143-146`. Let `u` solve `-∇·a_K∇u = ∇·F` on `Q = z + □_m`, with
`K ≥ m`. Beyond a random depth `X` with an exponential tail, the energy of `u` on the cubes
`x + □_{m-j}`, `x ∈ z + □_{m-1}`, is at most
`C 3^{(2C_α√γ - d)j} (∫_Q ν|∇u|² + 3^{(d+1)m} σ̄_m⁻¹ [F]²)`. One event serves all tops `K`, all
solutions and all loads. This is the energy bound of SS Proposition 2.2 (`cutoff_regularity`) at the
exponent `1 - C_α√γ`, squared and rescaled.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open SpontaneousStochasticity SpontaneousStochasticity.CutoffRegularity
  SpontaneousStochasticity.Holdercut

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- A load with finite Hölder seminorm has a representative whose difference quotients are at most
`[F] + δ`. -/
private theorem exists_load_representative {Q : Set (Vec d)} {F : Vec d → Vec d}
    (hF : holderHalfSeminorm Q F < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Vec d → Vec d, g =ᵐ[volume.restrict Q] F ∧
      holdercutDataSeminorm Q g ≤ ENNReal.ofReal ((holderHalfSeminorm Q F).toReal + δ) := by
  have hlt : holderHalfSeminorm Q F < ENNReal.ofReal ((holderHalfSeminorm Q F).toReal + δ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hF.ne).2 (lt_add_of_pos_right _ hδ)
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hgF, hg⟩ := iInf_lt_iff.1 hg
  refine ⟨g, hgF, le_trans ?_ hg.le⟩
  have hn (v : Vec d) : euclideanNorm v = vecNorm v := by
    rw [euclideanNorm, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg v)]
  unfold holdercutDataSeminorm holderHalfSup
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun _ ↦ ?_
  exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (by rw [euclideanDist, euclideanDist, hn, hn]))

/-- The energy on a cube in terms of the normalized norm of the gradient. -/
private theorem setIntegral_cube_energy (ν : ℝ) (x : Vec d) (l : ℤ) (G : Vec d → Vec d) :
    ∫ y in cube x l, ν * vecNormSq (G y) =
      ((3 : ℝ) ^ l) ^ d *
        (ν * normalizedL2On (cube x l) (fun y ↦ Real.sqrt (vecNormSq (G y))) ^ 2) := by
  have h0 : ((3 : ℝ) ^ l) ^ d ≠ 0 := by positivity
  simp only [normalizedL2On_sq, Real.sq_sqrt (vecNormSq_nonneg _), volumeAverage,
    TwoLevel.chain_volume_cube,
    integral_const_mul]
  field_simp

/-- The estimate of the normalized norms, squared and multiplied by the volume of the small cube. -/
private theorem energy_rescale {ν s N N₀ H C β : ℝ} {m : ℤ} {j : ℕ} (hν : 0 ≤ ν) (hs : 0 < s)
    (hN : 0 ≤ N)
    (h : Real.sqrt ν * N ≤ C * (3 : ℝ) ^ (β * j) *
      (Real.sqrt ν * N₀ + (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * H)) :
    ((3 : ℝ) ^ (m - j)) ^ d * (ν * N ^ 2) ≤ 2 * C ^ 2 * (3 : ℝ) ^ ((2 * β - d) * j) *
      (((3 : ℝ) ^ m) ^ d * (ν * N₀ ^ 2) + (3 : ℝ) ^ (((d : ℝ) + 1) * m) * s⁻¹ * H ^ 2) := by
  have h3 : (0 : ℝ) < 3 := three_pos
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg ν) hN) h 2
  have hadd := add_sq_le (a := Real.sqrt ν * N₀)
    (b := (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * H)
  have ht : ((3 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = (3 : ℝ) ^ (m : ℝ) := by
    rw [← Real.rpow_mul_natCast h3.le]
    congr 1
    push_cast
    ring
  simp only [mul_pow, inv_pow, Real.sq_sqrt hν, Real.sq_sqrt hs.le, ht] at hsq hadd
  have hV : ((3 : ℝ) ^ (m - j)) ^ d * ((3 : ℝ) ^ (β * j)) ^ 2 =
      (3 : ℝ) ^ ((2 * β - d) * j) * ((3 : ℝ) ^ m) ^ d := by
    simp only [← Real.rpow_intCast, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_add h3]
    congr 1
    push_cast
    ring
  have hW : (3 : ℝ) ^ (((d : ℝ) + 1) * m) = ((3 : ℝ) ^ m) ^ d * (3 : ℝ) ^ (m : ℝ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_add h3]
    congr 1
    ring
  calc _ ≤ ((3 : ℝ) ^ (m - j)) ^ d * (C ^ 2 * ((3 : ℝ) ^ (β * j)) ^ 2 *
        (2 * (ν * N₀ ^ 2 + s⁻¹ * (3 : ℝ) ^ (m : ℝ) * H ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (hsq.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hadd (by positivity)
    _ = _ := by
        rw [hW]
        linear_combination (C ^ 2 * (2 * (ν * N₀ ^ 2 + s⁻¹ * (3 : ℝ) ^ (m : ℝ) * H ^ 2))) * hV

/-- **Energy on small cubes with a load** (in the proof of Lemma 13.5(a), `14-forced.tex:143-146`),
at every finite top `K ≥ m`. The constants depend on `d` and `c⋆`; the depth `X` depends on the cube
`z + □_m` and on the model `M`, hence also on its viscosity `ν`, and not on `K`, the solution `u` or
the load `F`. -/
theorem foEnergy_small_cube (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C Cα γ0 : ℝ, 1 ≤ C ∧ 1 ≤ Cα ∧ 0 < γ0 ∧ Cα * Real.sqrt γ0 ≤ 1 / 8 ∧
      ∀ γ ≤ γ0, ∀ M : ABKModel d, IsShellModel M γ cstar → ∀ (z : Vec d) (m : ℤ),
      ∃ X : (ℤ → ShellField d) → ℕ, Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {ω | j ≤ X ω} ≤ ENNReal.ofReal (C * Real.exp (-(2 * j)))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ K : ℤ, m ≤ K → ∀ (u : H1Function (cube z m)) (F : Vec d → Vec d),
          IsDivFormWeakSolutionOn (coeffField M.nu K ω) (cube z m) u F →
          holderHalfSeminorm (cube z m) F < ⊤ →
          ∀ x ∈ cube z (m - 1), ∀ j : ℕ, X ω ≤ j →
            IntegrableOn (fun y ↦ M.nu * vecNormSq (u.grad y)) (cube x (m - j)) ∧
            ∫ y in cube x (m - j), M.nu * vecNormSq (u.grad y) ≤
              C * (3 : ℝ) ^ ((2 * Cα * Real.sqrt γ - d) * j) *
                ((∫ y in cube z m, M.nu * vecNormSq (u.grad y)) +
                  (3 : ℝ) ^ (((d : ℝ) + 1) * m) * (sigmaBar M m)⁻¹ *
                    (holderHalfSeminorm (cube z m) F).toReal ^ 2) := by
  obtain ⟨kC, C1, Creg, γ1, hkC, -, hCreg, hγ1, _, -, hmain⟩ := cutoff_regularity d cstar hc
  have hC0 : 0 < Creg := zero_lt_one.trans_le hCreg
  have h16 : 0 < (16 * Creg)⁻¹ := by positivity
  have hexp1 : 1 ≤ Real.exp (4 * Creg ^ 2) := Real.one_le_exp (by positivity)
  have hCreg2 : Creg ≤ 2 * Creg ^ 2 := by nlinarith only [hCreg]
  refine ⟨2 * Creg ^ 2 * Real.exp (4 * Creg ^ 2), 2 * Creg, min γ1 ((16 * Creg)⁻¹ ^ 2),
    one_le_mul_of_one_le_of_one_le (hCreg.trans hCreg2) hexp1, by linarith only [hCreg],
    lt_min hγ1 (by positivity), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
      (Real.sqrt_sq h16.le)) (by positivity)).trans_eq ?_
    field_simp
    norm_num
  intro γ hγ M hM z m
  obtain rfl : M.gamma = γ := hM.1
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hsγ : 0 ≤ Real.sqrt M.gamma := Real.sqrt_nonneg _
  have hsmall : Real.sqrt M.gamma ≤ (16 * Creg)⁻¹ :=
    (Real.sqrt_le_sqrt (hγ.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq h16.le)
  have hβ : 2 * Creg * Real.sqrt M.gamma ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have hα : 0 < 1 - 2 * Creg * Real.sqrt M.gamma := by linarith only [hβ]
  have hα1 : 1 - 2 * Creg * Real.sqrt M.gamma ≤ 1 - Creg * Real.sqrt M.gamma := by
    linarith only [mul_nonneg hC0.le hsγ]
  obtain ⟨-, -, hXm, -, htail, hae⟩ := hmain (ivbridge_shellLaw M hM hc)
    (hγ.trans (min_le_left _ _)) m z
    ⟨M.nu, M.nu_pos⟩ _ hα hα1
  refine ⟨_, hXm, fun j ↦ (htail j).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · -- the tail: `(1 - α)² = 4 C_reg² γ`
    have he : -((1 - (1 - 2 * Creg * Real.sqrt M.gamma)) ^ 2 * ((j : ℝ) - Creg)) /
      (Creg * M.gamma) =
        4 * Creg ^ 2 - 4 * Creg * j := by
      rw [sub_sub_cancel, mul_pow, Real.sq_sqrt hγ0.le]
      field_simp
      ring
    rw [he, mul_assoc (2 * Creg ^ 2), ← Real.exp_add]
    refine mul_le_mul hCreg2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    nlinarith only [hCreg, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  filter_upwards [hae] with ω ⟨_, hω, H⟩ K hK u F hu hF x hx j hXj
  have hj1 : 1 ≤ j := le_trans (by simp only [literalCutoffDepth]; split_ifs <;> omega) hXj
  -- the small cube lies in `Q`
  have hsub : cube x (m - j) ⊆ cube z m :=
    (TwoLevel.chainA_cube_subset x (show m - (j : ℤ) ≤ m - 1 by omega)).trans
      ((WeightedRecursion.cube_subset_cube_succ hx).trans_eq (by rw [sub_add_cancel]))
  have hxQ : x ∈ cube z m := TwoLevel.chainA_cube_subset z (sub_le_self m zero_le_one) hx
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar _ _).2
  have hint : IntegrableOn (fun y ↦ M.nu * vecNormSq (u.grad y)) (cube z m) := by
    refine Integrable.const_mul ?_ M.nu
    unfold vecNormSq vecDot
    exact integrable_finsetSum _ fun i _ ↦ (u.grad_memL2 i).integrable_mul (u.grad_memL2 i)
  refine ⟨hint.mono_set hsub, ?_⟩
  -- the field `a_K` in the notation of SS
  have ha : (coeffField M.nu K ω).toFun = fun y ↦ M.nu • (1 : Mat d) + (1 : ℝ) •
      (Cutoff.cutoff K (Gauge.cutoffSampleOfOmegaReg hγ0 ⟨ω, hω⟩)).toFun y := funext fun y ↦ by
    rw [one_smul]
    exact (ivbridge_coeffField_split M.nu K ω y).trans
      (congrArg _ (ivbridge_cutoff_eq M hγ0 hω K y))
  -- the bound with `[F] + δ`
  have key : ∀ δ : ℝ, 0 < δ → ∫ y in cube x (m - j), M.nu * vecNormSq (u.grad y) ≤
      2 * Creg ^ 2 * (3 : ℝ) ^ ((2 * (2 * Creg * Real.sqrt M.gamma) - d) * j) *
        ((∫ y in cube z m, M.nu * vecNormSq (u.grad y)) + (3 : ℝ) ^ (((d : ℝ) + 1) * m) *
          (sigmaBar M m)⁻¹ * ((holderHalfSeminorm (cube z m) F).toReal + δ) ^ 2) := by
    intro δ hδ
    obtain ⟨g, hgF, hg⟩ := exists_load_representative hF hδ
    have hug : IsDivFormWeakSolutionOn (coeffField M.nu K ω) (cube z m) u g := fun φ ↦
      (hu φ).trans (congrArg Neg.neg (integral_congr_ae (hgF.mono fun y hy ↦ by
        change vecDot (F y) _ = vecDot (g y) _
        rw [hy])))
    have hQ := ivcell_cube_eq_openCube z m
    obtain ⟨w, hwg, hw⟩ : ∃ w : H1Function (openCube z ((3 : ℝ) ^ m)), w.grad = u.grad ∧
        IsDivFormWeakSolutionOn (coeffField M.nu K ω).toFun (openCube z ((3 : ℝ) ^ m)) w g := by
      rw [← hQ]
      exact ⟨u, rfl, hug⟩
    rw [ha] at hw
    have hloc :=
      (H true (some K) (by simpa using hK) g (hQ ▸ hg.trans_lt ENNReal.ofReal_lt_top) w hw _
      (Or.inl rfl)).2 x ⟨ivcell_cube_eq_openCube z (m - 1) ▸ hx, hQ ▸ hxQ⟩ (m - j) (by omega)
    have hW : Classical.truncatedOpenCube z x ((3 : ℝ) ^ m) ((3 : ℝ) ^ (m - (j : ℤ))) =
      cube x (m - j) := by
      rw [Classical.truncatedOpenCube, ← ivcell_cube_eq_openCube, ← hQ, Set.inter_eq_left.2 hsub]
    have hexp : (1 - (1 - 2 * Creg * Real.sqrt M.gamma)) * ((m : ℝ) - ((m - j : ℤ) : ℝ)) =
        2 * Creg * Real.sqrt M.gamma * j := by
      push_cast
      ring
    dsimp only at hloc
    rw [hW, hexp, hwg, ← hQ] at hloc
    rw [setIntegral_cube_energy, setIntegral_cube_energy]
    refine energy_rescale M.nu_pos.le hσ (normalizedL2On_nonneg _ _) (hloc.trans ?_)
    have hH := ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hδ.le) hg
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH ?_))
      (by positivity)
    positivity
  -- `δ → 0`
  have hlim := ge_of_tendsto ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) key)
  rw [add_zero, ← mul_assoc 2 (2 * Creg)] at hlim
  refine hlim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hexp1) (by positivity)) ?_)
  exact add_nonneg (integral_nonneg fun y ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
    (by positivity)

end ScalarMultifractal.Forced
