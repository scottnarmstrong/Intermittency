module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Paths.Rate.Quenched

import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Ext.Increments.Observable
import IntermittentField.Ext.Increments.Radius
import IntermittentField.Frozen.inviscidIncrements
import IntermittentField.Frozen.inviscidSolution_scaling
import IntermittentField.Inviscid.Cells.Struct
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Increments.Ball

/-!
# The increments of the inviscid solution in the mean

`sections/12-paths.tex:40-48`. The increments of `u⁰_m[ξ]` over displacements of size `3^{m-K}` have the moment
`C 3^{mp} 3^{-(p-a)K}`, for every rate `a` with `S⁰_p(N) ≤ 3^{aN}` for large `N`, uniformly in `m` and in the unit
slope: the statement for `m = 0` is the annealed upper bound of *The intermittent field*, Theorem 3.17, averaged over
the displacements, and the general case follows by the scaling of the inviscid solutions.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Increments
open scoped ENNReal Pointwise

namespace ScalarMultifractal.Paths.Rate

variable {d : ℕ}

/-- The mean over a dilated cube. -/
private theorem avg_smul (k m : ℤ) (f : Vec d → ℝ≥0∞) :
    (volume (cube (0 : Vec d) (k + m)))⁻¹ * ∫⁻ x in cube 0 (k + m), f x =
      (volume (cube (0 : Vec d) k))⁻¹ * ∫⁻ x in cube 0 k, f ((3 : ℝ) ^ m • x) := by
  have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
  have hpre : (fun x : Vec d ↦ (3 : ℝ) ^ m • x) ⁻¹' cube 0 (k + m) = cube 0 k := by
    have h := ivcells_smul_cube (0 : Vec d) k m
    rw [smul_zero] at h
    rw [← h, Set.preimage_smul₀ h3, inv_smul_smul₀ h3]
  have hemb : MeasurableEmbedding fun x : Vec d ↦ (3 : ℝ) ^ m • x := measurableEmbedding_const_smul₀ h3
  set a : ℝ≥0∞ := ENNReal.ofReal |((3 : ℝ) ^ m) ^ Module.finrank ℝ (Vec d)|⁻¹ with ha
  have ha0 : a ≠ 0 := by rw [ha]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hat : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap : Measure.map (fun x : Vec d ↦ (3 : ℝ) ^ m • x) volume = a • volume := by
    rw [Measure.map_addHaar_smul volume h3, ha, abs_inv]
  have h1 : a * ∫⁻ x in cube 0 (k + m), f x = ∫⁻ x in cube 0 k, f ((3 : ℝ) ^ m • x) := by
    rw [← hpre, ← hemb.lintegral_map, ← hemb.restrict_map, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have h2 : volume (cube (0 : Vec d) k) = a * volume (cube (0 : Vec d) (k + m)) := by
    rw [← hpre, ← hemb.map_apply, hmap, Measure.smul_apply, smul_eq_mul]
  rw [← h1, h2, ENNReal.mul_inv (.inl ha0) (.inl hat), mul_mul_mul_comm, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- The increments of a dilated function. -/
private theorem incAvg_smul {u v : Vec d → ℝ} (m : ℤ) {l : ℤ} (hl : l ≤ -1) {p : ℝ}
    (h : ∀ y ∈ closure (cube (0 : Vec d) 0), ((3 : ℝ) ^ m)⁻¹ * u ((3 : ℝ) ^ m • y) = v y) :
    incAvg u p (-2 + m) (l + m) = ENNReal.ofReal (((3 : ℝ) ^ m) ^ p) * incAvg v p (-2) l := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have ht : ENNReal.ofReal (((3 : ℝ) ^ m) ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h' (y : Vec d) (hy : y ∈ cube (0 : Vec d) 0) : u ((3 : ℝ) ^ m • y) = (3 : ℝ) ^ m * v y := by
    rw [← h y (subset_closure hy), mul_inv_cancel_left₀ h3.ne']
  rw [incAvg, avg_smul, incAvg, mul_left_comm, ← lintegral_const_mul' _ _ ht]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_cube _ _) fun z hz ↦ ?_
  rw [avg_smul, mul_left_comm, ← lintegral_const_mul' _ _ ht]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_cube _ _) fun w hw ↦ ?_
  have hlt : (3 : ℝ) ^ l ≤ 3 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hl
  rw [Dimension.cube_eq_ball, mem_ball_zero_iff] at hz hw
  norm_num at hz hlt
  have hz' : z ∈ cube (0 : Vec d) 0 := by
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff]; norm_num; linarith
  have hzw : z + w ∈ cube (0 : Vec d) 0 := by
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff]
    have := norm_add_le z w
    norm_num
    linarith
  rw [← smul_add, h' _ hzw, h' _ hz', ← mul_sub, abs_mul, abs_of_pos h3, Real.mul_rpow h3.le (abs_nonneg _),
    ENNReal.ofReal_mul (by positivity)]

/-- The two orders of integration. -/
private theorem incAvg_eq_incMean {v : Vec d → ℝ} (hv : Continuous v) {p : ℝ} (hp : 0 < p) (l : ℤ) :
    incAvg v p (-2) l = (volume (cube (0 : Vec d) (-2)))⁻¹ * incMean v p l := by
  have hf : Continuous fun q : Vec d × Vec d ↦ |v (q.1 + q.2) - v q.1| ^ p :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ .inr hp.le
  have hi : (volume (cube (0 : Vec d) l))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (volume_cube_pos _ _).ne'
  rw [incAvg, incMean, lintegral_const_mul' _ _ hi]
  congr 2
  rw [lintegral_lintegral_swap hf.measurable.ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun w ↦ lintegral_congr fun z ↦ ?_
  exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le).symm

/-- The mean over the ball of displacements, by the sample averages over `A_*`. -/
private theorem ballMean_eq_lintegral (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    {r : ℝ} (hr : r ≤ (3 : ℝ) ^ (-4 : ℤ)) (ω : ℤ → ShellField d) :
    haveI : NeZero d := ⟨by omega⟩
    ballMean (inviscidSolution 0 ξ ω) p r = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ *
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ENNReal.ofReal (volumeAverage (cube 0 (-2)) fun x ↦
        |inviscidSolution 0 ξ ω (x + WithLp.ofLp z) - inviscidSolution 0 ξ ω x| ^ p) := by
  have : NeZero d := ⟨by omega⟩
  rw [← lintegral_subtype_comap Metric.isOpen_ball.measurableSet]
  exact (lintegral_inviscidIncrement_eq hd hp ⟨WithLp.toLp 2 ξ, by
    rw [mem_sphere_zero_iff_norm]; exact hξ⟩ hr ω).symm

/-- The mean over the ball of displacements, in expectation. -/
private theorem lintegral_ballMean_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) {U : (ℤ → ShellField d) → Vec d → Vec d → ℝ}
    (hU : Measurable fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2)
    (hUc : ∀ ω, Continuous fun z : Vec d × Vec d ↦ U ω z.1 z.2)
    (hUeq : ∀ᵐ ω ∂M.P.toMeasure, ∀ e, U ω e = inviscidSolution 0 e ω) {p Cp a : ℝ} (hp : 0 < p) (hCp : 0 < Cp)
    (ha : 0 ≤ a) (hap : a ≤ p) {L : ℤ} {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    (hF : ∀ N : ℤ, L ≤ N → ∀ (s : ℝ) (hs : s ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), (3 : ℝ) ^ (-N - 1) ≤ s → s < (3 : ℝ) ^ (-N) →
      ∀ e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ ω, ENNReal.ofReal (inviscidIncrement hd p hp e (radialDisplacement s hs v) ω) ∂M.P.toMeasure ≤
          ENNReal.ofReal (Cp * s ^ p * (3 : ℝ) ^ (a * N)))
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ (3 : ℝ) ^ (-L)) (hr4 : r ≤ (3 : ℝ) ^ (-4 : ℤ)) :
    ∫⁻ ω, ballMean (inviscidSolution 0 ξ ω) p r ∂M.P.toMeasure ≤ ENNReal.ofReal (Cp * r ^ (p - a)) := by
  set E := EuclideanSpace ℝ (Fin d)
  set B := Metric.ball (0 : E) r with hB
  have hB0 : volume B ≠ 0 := (Metric.measure_ball_pos volume _ hr0).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  set G : (ℤ → ShellField d) → E → ℝ≥0∞ := fun ω z ↦ ENNReal.ofReal (volumeAverage (cube 0 (-2)) fun x ↦
    |U ω ξ (x + WithLp.ofLp z) - U ω ξ x| ^ p) with hG
  have hGm : Measurable (Function.uncurry G) := by
    have hz : Measurable fun q : (ℤ → ShellField d) × E ↦ (q.1, ξ, WithLp.ofLp q.2) :=
      measurable_fst.prodMk (measurable_const.prodMk ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp ((inc_observable hU hUc hp.le).1.comp hz)
  have hGle : ∀ z ∈ B, ∫⁻ ω, G ω z ∂M.P.toMeasure ≤ ENNReal.ofReal (Cp * r ^ (p - a)) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · refine le_of_eq_of_le ?_ zero_le
      simp [hG, volumeAverage, Real.zero_rpow hp.ne']
    set s := ‖z‖ with hsd
    have hs0 : 0 < s := norm_pos_iff.2 hz0
    have hsr : s < r := by rwa [hB, mem_ball_zero_iff] at hz
    have hs : s ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) := ⟨hs0, hsr.le.trans hr4⟩
    obtain ⟨N, hLN, h1, h2⟩ := inc_exists_radius_depth hs0 (hsr.trans_le hr)
    let v : Metric.sphere (0 : E) 1 := ⟨s⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs0.ne']⟩
    let e : Metric.sphere (0 : E) 1 := ⟨WithLp.toLp 2 ξ, by rw [mem_sphere_zero_iff_norm]; exact hξ⟩
    have hv : (radialDisplacement s hs v).1 = z := smul_inv_smul₀ hs0.ne' z
    have heq : ∫⁻ ω, G ω z ∂M.P.toMeasure =
        ∫⁻ ω, ENNReal.ofReal (inviscidIncrement hd p hp e (radialDisplacement s hs v) ω) ∂M.P.toMeasure := by
      refine lintegral_congr_ae (hUeq.mono fun ω hω ↦ ?_)
      simp only [hG, inviscidIncrement, hv, hω, e]
    rw [heq]
    refine (hF N hLN s hs h1 h2 e v).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((inc_radius_power_bounds hs0 ha ha h1 h2.le).2.trans ?_) hCp.le
    exact Real.rpow_le_rpow hs0.le hsr.le (by linarith)
  calc ∫⁻ ω, ballMean (inviscidSolution 0 ξ ω) p r ∂M.P.toMeasure
      = ∫⁻ ω, (volume B)⁻¹ * (∫⁻ z in B, G ω z) ∂M.P.toMeasure := by
        refine lintegral_congr_ae (hUeq.mono fun ω hω ↦ ?_)
        dsimp only
        rw [ballMean_eq_lintegral hd hp hξ hr4]
        simp only [hG, hω]
        rfl
    _ = (volume B)⁻¹ * ∫⁻ z in B, ∫⁻ ω, G ω z ∂M.P.toMeasure := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0), lintegral_lintegral_swap hGm.aemeasurable]
    _ ≤ (volume B)⁻¹ * ∫⁻ _ in B, ENNReal.ofReal (Cp * r ^ (p - a)) :=
        mul_le_mul' le_rfl (setLIntegral_mono' Metric.isOpen_ball.measurableSet hGle)
    _ = _ := by rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hB0 hBt, mul_one]

/-- The uniform bound of *The intermittent field*, Theorem 3.17(a), at a fixed pair of directions. -/
private theorem exists_increment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ (p : ℝ) (hp : 2 ≤ p),
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∃ Cp : ℝ, 0 < Cp ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u) ∧
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 4 ≤ N) (s : ℝ) (hs : s ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))),
      (3 : ℝ) ^ (-N - 1) ≤ s → s < (3 : ℝ) ^ (-N) → ∀ e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ ω, ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp) e (radialDisplacement s hs v) ω)
          ∂M.P.toMeasure ≤ ENNReal.ofReal (Cp * s ^ p) * inviscidStructureFn M e' p N (by omega) := by
  obtain ⟨γ₁, -, hsel, H⟩ := inviscidIncrements d hd cstar hcstar
  obtain ⟨γ₂, c, γm, _, hγm, hγ₂, hγ₂1, -, hc, -, -, H⟩ := H κ hκ
  refine ⟨c, γ₂, hc, hγm.trans_le hγ₂, fun γ hγ hle p hp hpc ↦ ?_⟩
  obtain ⟨-, Cp, hCp, H⟩ := H γ hγ hle
  refine ⟨Cp p, hCp p ⟨hp, hpc⟩, fun M hM hRot ↦ ⟨hsel γ hγ (hle.trans hγ₂1) M hM hRot, ?_⟩⟩
  obtain ⟨-, ξp, -, H, -⟩ := H M hM hRot p ⟨hp, hpc⟩
  intro e' he' N hN s hs h1 h2 e v
  have h := (H e' he' N hN s h1 h2).2
  refine le_trans (lintegral_mono fun ω ↦ ?_) h
  exact le_iSup₂ (f := fun e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ENNReal.ofReal
    (inviscidIncrement hd p (zero_lt_two.trans_le hp) e (radialDisplacement s hs v) ω)) e v

/-- The increments of `u⁰_0[ξ]`. -/
private theorem lintegral_incAvg_zero_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d)
    {U : (ℤ → ShellField d) → Vec d → Vec d → ℝ}
    (hU : Measurable fun z : (ℤ → ShellField d) × Vec d × Vec d ↦ U z.1 z.2.1 z.2.2)
    (hUc : ∀ ω, Continuous fun z : Vec d × Vec d ↦ U ω z.1 z.2)
    (hUeq : ∀ᵐ ω ∂M.P.toMeasure, ∀ e, U ω e = inviscidSolution 0 e ω) {p Cp a : ℝ} (hp0 : 0 < p) (hCp : 0 < Cp)
    (ha : 0 ≤ a) (hap : a ≤ p) {L : ℤ} (hL4 : 4 ≤ L)
    (hF : ∀ N : ℤ, L ≤ N → ∀ (s : ℝ) (hs : s ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), (3 : ℝ) ^ (-N - 1) ≤ s → s < (3 : ℝ) ^ (-N) →
      ∀ e v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ ω, ENNReal.ofReal (inviscidIncrement hd p hp0 e (radialDisplacement s hs v) ω) ∂M.P.toMeasure ≤
          ENNReal.ofReal (Cp * s ^ p * (3 : ℝ) ^ (a * N)))
    {KB : ℝ≥0∞} {j : ℕ} (hKBt : KB ≠ ⊤)
    (HB : ∀ (u : Vec d → ℝ) (N : ℕ) (r : ℝ), (3 : ℝ) ^ (-(N : ℤ) - 1) ≤ r → r < (3 : ℝ) ^ (-(N : ℤ)) →
      incMean u p (-(N : ℤ) - j) ≤ KB * ballMean u p r)
    {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1) {K : ℤ} (hK : L + j ≤ K) :
    AEMeasurable (fun ω ↦ incAvg (inviscidSolution 0 ξ ω) p (-2) (-K)) M.P.toMeasure ∧
    ∫⁻ ω, incAvg (inviscidSolution 0 ξ ω) p (-2) (-K) ∂M.P.toMeasure ≤ (volume (cube (0 : Vec d) (-2)))⁻¹ * KB *
      ENNReal.ofReal (Cp * (3 : ℝ) ^ ((p - a) * j) * (3 : ℝ) ^ (-((p - a) * K))) := by
  constructor
  · have hm : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦
        ENNReal.ofReal (|U q.1.1 ξ (q.1.2 + q.2) - U q.1.1 ξ q.1.2| ^ p) := by
      have h1 : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦ U q.1.1 ξ (q.1.2 + q.2) :=
        hU.comp (measurable_fst.fst.prodMk (measurable_const.prodMk (measurable_fst.snd.add measurable_snd)))
      have h2 : Measurable fun q : ((ℤ → ShellField d) × Vec d) × Vec d ↦ U q.1.1 ξ q.1.2 :=
        hU.comp (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd))
      exact ((h1.sub h2).abs.pow_const p).ennreal_ofReal
    refine Measurable.aemeasurable (f := fun ω ↦ incAvg (U ω ξ) p (-2) (-K)) ?_ |>.congr
      (hUeq.mono fun ω hω ↦ by dsimp only; rw [hω])
    exact ((hm.lintegral_prod_right'.const_mul _).lintegral_prod_right').const_mul _
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, K = N + j := ⟨(K - j).toNat, by
      have := hL4
      omega⟩
    have hLN : L ≤ N := by omega
    set r : ℝ := (3 : ℝ) ^ (-(N : ℤ) - 1) with hr
    have hr0 : 0 < r := by positivity
    have hrN : r < (3 : ℝ) ^ (-(N : ℤ)) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hrL {L' : ℤ} (h : L' ≤ L) : r ≤ (3 : ℝ) ^ (-L') := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 := lintegral_ballMean_le hd M hU hUc hUeq hp0 hCp ha hap hξ hF hr0 (hrL le_rfl) (hrL hL4)
    have h2 : ∀ᵐ ω ∂M.P.toMeasure, incAvg (inviscidSolution 0 ξ ω) p (-2) (-((N : ℤ) + j)) ≤
        (volume (cube (0 : Vec d) (-2)))⁻¹ * KB * ballMean (inviscidSolution 0 ξ ω) p r := by
      filter_upwards [hUeq] with ω hω
      have hc : Continuous (inviscidSolution 0 ξ ω) := by
        rw [← hω]; exact (hUc ω).comp (Continuous.prodMk_right ξ)
      rw [incAvg_eq_incMean hc hp0, mul_assoc, neg_add']
      exact mul_le_mul' le_rfl (HB _ N r le_rfl hrN)
    refine (lintegral_mono_ae h2).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_cube_pos _ _).ne') hKBt)]
    refine mul_le_mul' le_rfl (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCp.le
    rw [hr, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith only [hap]

/-- **The increments of the inviscid solutions in the mean.** -/
theorem exists_lintegral_incAvg_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
    p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (a : ℝ) (N₁ : ℤ), 0 ≤ a → a ≤ p →
    (∀ N hN, N₁ ≤ N → inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal ((3 : ℝ) ^ (a * N))) →
    ∃ (C : ℝ) (K₀ : ℤ), 0 < C ∧ ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ m K : ℤ, K₀ ≤ K →
      AEMeasurable (fun ω ↦ incAvg (inviscidSolution m ξ ω) p (m - 2) (m - K)) M.P.toMeasure ∧
      ∫⁻ ω, incAvg (inviscidSolution m ξ ω) p (m - 2) (m - K) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ m) ^ p * (3 : ℝ) ^ (-((p - a) * K))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, γ₂, hc, hγ₂, H₁⟩ := exists_increment_le d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, H₃⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ₄, hγ₄, H₄⟩ := inviscidSolution_scaling d hd cstar hcstar
  obtain ⟨KB, j, hKB0, hKBt, HB⟩ := exists_ballMean_shell d
  refine ⟨c, min γ₂ (min γ₃ γ₄), hc, lt_min hγ₂ (lt_min hγ₃ hγ₄), ?_⟩
  intro γ hγ hle p hp hpc M hM hRot e' he' a N₁ ha hap hS
  simp only [le_min_iff] at hle
  obtain ⟨Cp, hCp, H₁⟩ := H₁ γ hγ hle.1 p hp hpc
  obtain ⟨hsel, H₁⟩ := H₁ M hM hRot
  obtain ⟨α, -, H₃⟩ := H₃ γ hγ hle.2.1
  obtain ⟨hlim, hlin⟩ := H₃ M hM hRot
  obtain ⟨hT, hscale⟩ := H₄ γ hγ hle.2.2 M hM hRot
  have hp0 : 0 < p := by linarith
  set μ := M.P.toMeasure with hμ
  obtain ⟨U, hU, hUeq, hUc⟩ := inc_exists_measurable_solution (P := μ) (m := 0)
    (hsel.mono fun ω h e ↦ h 0 e) (hlin.mono fun ω h ↦ h 0)
  set L : ℤ := max 4 N₁ with hL
  have hL4 : 4 ≤ L := le_max_left _ _
  have h0 := fun (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (K : ℤ) (hK : L + j ≤ K) ↦
    lintegral_incAvg_zero_le hd M hU hUc hUeq hp0 hCp ha hap hL4 (fun N hN s hs h1 h2 e v ↦ by
      refine (H₁ e' he' N (hL4.trans hN) s hs h1 h2 e v).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hCp.le (Real.rpow_nonneg hs.1.le _))]
      exact mul_le_mul' le_rfl (hS N _ ((le_max_right _ _).trans hN))) hKBt
      (fun u N r h1 h2 ↦ (HB u p N r h1 h2).2) hξ hK
  -- the scaling
  set D : ℝ≥0∞ := (volume (cube (0 : Vec d) (-2)))⁻¹ * KB with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_cube_pos _ _).ne') hKBt
  have hD0 : D ≠ 0 := mul_ne_zero (ENNReal.inv_ne_zero.2 (volume_cube_lt_top _ _).ne) hKB0
  refine ⟨D.toReal * (Cp * (3 : ℝ) ^ ((p - a) * j)), L + j, by
    have := ENNReal.toReal_pos hD0 hDt; positivity, fun ξ hξ m K hK ↦ ?_⟩
  obtain ⟨hm, hle0⟩ := h0 ξ hξ K hK
  have hTm := hT m
  have heq : (fun ω ↦ incAvg (inviscidSolution m ξ ω) p (m - 2) (m - K)) =ᵐ[μ] fun ω ↦
      ENNReal.ofReal (((3 : ℝ) ^ m) ^ p) *
        incAvg (inviscidSolution 0 ξ (SpontaneousStochasticity.Shell.dilate γ m ω)) p (-2) (-K) := by
    filter_upwards [hscale] with ω hω
    have h := hω 0 m ξ
    rw [zero_add] at h
    have := incAvg_smul (p := p) m (show -K ≤ -1 by omega) h
    rwa [show -2 + m = m - 2 by ring, show -K + m = m - K by ring] at this
  have hm' : AEMeasurable (fun ω ↦ incAvg (inviscidSolution 0 ξ ω) p (-2) (-K))
      (μ.map (SpontaneousStochasticity.Shell.dilate γ m)) := by rwa [hTm.map_eq]
  refine ⟨((hm'.comp_aemeasurable hTm.aemeasurable).const_mul _).congr heq.symm, ?_⟩
  rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map' hm' hTm.aemeasurable, hTm.map_eq]
  refine (mul_le_mul' le_rfl hle0).trans (le_of_eq ?_)
  nth_rw 1 [← ENNReal.ofReal_toReal hDt]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end ScalarMultifractal.Paths.Rate
