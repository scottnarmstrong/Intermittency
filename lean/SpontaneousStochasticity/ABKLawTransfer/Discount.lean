module

public import SpontaneousStochasticity.ABKLawTransfer.Occupation
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartResolventAlgebra
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-!
# The discount identity for signed ABK occupations

The identity at shifts `μ, λ > 0` extends to `μ = 0` by the uniform
vanishing-shift estimate. The maximum-principle bound controls the nested
resolvent on the difference of the two inner loads.
-/

public section

namespace SpontaneousStochasticity.ABKLawTransfer

open Algsuperdiff.Section3 Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set Filter
open SpontaneousStochasticity.Viscous
open scoped Topology

noncomputable section

variable {d : ℕ} [NeZero d]

private theorem abk_partGreen_discount_identity (A : WholeSpaceAnalyticData d)
    {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q) (lam : PositiveShift)
    {F : Vec d → ℝ} (hF : Measurable F) {D : ℝ} (hD : 0 ≤ D) (hFD : ∀ y, |F y| ≤ D)
    {x : Vec d} (hx : x ∈ Q) :
    let G := A.partGreenPotential hQ F hF hD hFD
    A.partC0Resolvent hQ lam F hF hFD x +
        (lam : ℝ) * A.partC0Resolvent hQ lam G (A.measurable_partGreenPotential hQ hF hD hFD)
          (A.abs_partGreenPotential_le hQ hF hD hFD) x = G x := by
  let G := A.partGreenPotential hQ F hF hD hFD
  let hG := A.measurable_partGreenPotential hQ hF hD hFD
  let hGD := A.abs_partGreenPotential_le hQ hF hD hFD
  let mu (n : ℕ) : PositiveShift := ⟨((n : ℝ) + 1)⁻¹, by
    change (0 : ℝ) < ((n : ℝ) + 1)⁻¹
    positivity⟩
  let Fₙ (n : ℕ) := A.partC0Resolvent hQ (mu n) F hF hFD
  let hFₙ (n : ℕ) := A.measurable_partC0Resolvent hQ (mu n) F hF hFD
  let hFₙD (n : ℕ) := A.abs_partC0Resolvent_le hQ (mu n) hF hD hFD
  have hmu : Tendsto (fun n => (mu n : ℝ)) atTop (𝓝 0) := by
    simpa only [mu, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hshift (n : ℕ) (y : Vec d) :
      A.partShiftResolvent hQ F hF hFD (mu n) y = Fₙ n y :=
    A.partShiftResolvent_of_pos hQ hF hFD (mu n).property y
  have hFₙlim : Tendsto (fun n => Fₙ n x) atTop (𝓝 (G x)) :=
    (TendstoUniformlyOn.tendsto_at (A.tendstoUniformlyOn_partShiftResolvent hQ hF hD hFD)
      hx).congr (fun n => hshift n x)
  have hdiff (n : ℕ) (y : Vec d) : |Fₙ n y - G y| ≤ A.partGreenRate hQ D * mu n := by
    rw [← hshift n y]
    exact A.abs_partShiftResolvent_sub_partGreenPotential_le hQ hF hD hFD y (mu n).property
  have hcomp : Tendsto (fun n => A.partC0Resolvent hQ lam (Fₙ n) (hFₙ n) (hFₙD n) x)
      atTop (𝓝 (A.partC0Resolvent hQ lam G hG hGD x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n => A.partGreenRate hQ D * mu n / (lam : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div] using
        (tendsto_const_nhds.mul hmu).div_const (lam : ℝ)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
    have hm : Measurable (fun y => Fₙ n y + (-1 : ℝ) * G y) :=
      (hFₙ n).add (measurable_const.mul hG)
    have hb (y : Vec d) : |Fₙ n y + (-1 : ℝ) * G y| ≤ A.partGreenRate hQ D * mu n := by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using hdiff n y
    have hEq := A.partC0Resolvent_add_const_mul hQ lam (-1) (hFₙ n) hG (hFₙD n) hGD hm hb x
    rw [Real.dist_eq, sub_eq_add_neg, ← neg_one_mul (A.partC0Resolvent hQ lam G hG hGD x), ← hEq]
    exact A.abs_partC0Resolvent_le hQ lam hm
      (mul_nonneg (A.partGreenRate_nonneg hQ hD) (mu n).property.le) hb x
  have hlam := (tendsto_const_nhds (x := (lam : ℝ)) (f := (atTop : Filter ℕ))).sub hmu
  have hlim := (tendsto_const_nhds (x := A.partC0Resolvent hQ lam F hF hFD x)
    (f := (atTop : Filter ℕ))).add (hlam.mul hcomp)
  have hpoint (n : ℕ) : Fₙ n x =
      A.partC0Resolvent hQ lam F hF hFD x +
        ((lam : ℝ) - (mu n : ℝ)) * A.partC0Resolvent hQ lam (Fₙ n) (hFₙ n) (hFₙD n) x :=
    A.partC0Resolvent_resolvent_identity hQ (mu n) lam hF hD hFD x
  simpa only [sub_zero] using tendsto_nhds_unique (hlim.congr fun n => (hpoint n).symm) hFₙlim

variable (M : ABKModel d) (omega : FullSample d M.gamma)
  (hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32)
  (hregular : omega.1.1 ∈ OmegaReg d M.gamma)

/-- The occupation version of (B_lambda+lambda B_lambda B_0=B_0).
The zero-extended representative is the continuation (B_0 F) on the cube. -/
theorem abk_occupation_discount_identity (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : PositiveShift) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hoff : ∀ y ∉ openCube z r, F y = 0)
    {x : Vec d} (hx : x ∈ openCube z r) :
    let G := viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
      z hr 0 le_rfl F hF hFD
    let B := fun a f => ∫ w, occupationIntegral (openCube z r) a f w
      ∂(abkLivePathLaw M omega x).toMeasure
    B lam F + (lam : ℝ) * B lam G = B 0 F := by
  dsimp only
  let j : OmegaReg d M.gamma := ⟨omega.1.1, hregular⟩
  let nu : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let hd := M.shellPrefix.dimension
  let A := viscousAnalyticData hg j nu hd
  let hQ := viscousCube_domain z r
  let G := viscousCubeRep hg j nu hd z hr 0 le_rfl F hF hFD
  have hD := (abs_nonneg (F 0)).trans (hFD 0)
  have hGoff := (viscousCubeRep_spec hg j nu hd z hr 0 le_rfl F hF hFD).1
  have hG : ⇑G = A.partGreenPotential hQ F hF hD hFD :=
    viscousCubeRep_eq_partGreenPotential hg j nu hd z hr F hF hD hFD
  have hGD (y : Vec d) : |G y| ≤ D * A.partTorsionBound hQ := by
    rw [congrFun hG y]
    exact A.abs_partGreenPotential_le hQ hF hD hFD y
  rw [← viscousCubeRep_eq_abk_occupation M omega hg hregular z hr lam lam.property.le hF hFD hoff hx,
    ← viscousCubeRep_eq_abk_occupation M omega hg hregular z hr 0 le_rfl hF hFD hoff hx,
    ← viscousCubeRep_eq_abk_occupation M omega hg hregular z hr lam lam.property.le
      G.continuous.measurable hGD hGoff hx]
  rw [congrFun (viscousCubeRep_eq_partC0Resolvent hg j nu hd z hr lam F hF hFD) x,
    congrFun (viscousCubeRep_eq_partC0Resolvent hg j nu hd z hr lam G G.continuous.measurable hGD) x]
  have hcomp : A.partC0Resolvent hQ lam G G.continuous.measurable hGD x =
      A.partC0Resolvent hQ lam (A.partGreenPotential hQ F hF hD hFD)
        (A.measurable_partGreenPotential hQ hF hD hFD)
        (A.abs_partGreenPotential_le hQ hF hD hFD) x :=
    A.partC0Resolvent_eq_of_eqOn hQ lam _ _ _ _ (fun y _ => congrFun hG y) x
  rw [hcomp, congrFun hG x]
  exact abk_partGreen_discount_identity A hQ lam hF hD hFD hx

/-- Recover the positive-discount comparison by using the zero comparison
on the load `F - lam * U`, where `U` is the shifted Dirichlet solution. -/
theorem viscousCubeRep_eq_abk_pos_of_zero (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : PositiveShift) {F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) (hoff : ∀ y ∉ openCube z r, F y = 0)
    {x : Vec d} (hx : x ∈ openCube z r) :
    viscousCubeRep hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ M.shellPrefix.dimension
      z hr lam lam.property.le F hF hFD x =
      ∫ w, occupationIntegral (openCube z r) lam F w ∂(abkLivePathLaw M omega x).toMeasure := by
  let j : OmegaReg d M.gamma := ⟨omega.1.1, hregular⟩
  let nu : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let hd := M.shellPrefix.dimension
  let Q := openCube z r
  let hQ := viscousCube_domain z r
  let U := viscousCubeRep hg j nu hd z hr lam lam.property.le F hF hFD
  let G (y : Vec d) := F y - (lam : ℝ) * U y
  let μ := (abkLivePathLaw M omega x).toMeasure
  have hD := (abs_nonneg (F 0)).trans (hFD 0)
  have hU (y : Vec d) : |U y| ≤ D / (lam : ℝ) := by
    change |viscousCubeRep hg j nu hd z hr lam lam.property.le F hF hFD y| ≤ _
    rw [congrFun (viscousCubeRep_eq_partC0Resolvent hg j nu hd z hr lam F hF hFD) y]
    exact (viscousAnalyticData hg j nu hd).abs_partC0Resolvent_le hQ lam hF hD hFD y
  have hmul (y : Vec d) : |(lam : ℝ) * U y| ≤ (lam : ℝ) * (D / (lam : ℝ)) := by
    rw [abs_mul, abs_of_nonneg lam.property.le]
    exact mul_le_mul_of_nonneg_left (hU y) lam.property.le
  have hscaled : Measurable (fun y => (lam : ℝ) * U y) :=
    measurable_const.mul U.continuous.measurable
  have hG : Measurable G := hF.sub hscaled
  have hGD (y : Vec d) : |G y| ≤ D + (lam : ℝ) * (D / (lam : ℝ)) :=
    (abs_sub _ _).trans (add_le_add (hFD y) (hmul y))
  obtain ⟨hU₀, u, hu, hweak⟩ := viscousCubeRep_spec hg j nu hd z hr lam lam.property.le F hF hFD
  have hG₀ (y : Vec d) (hy : y ∉ Q) : G y = 0 := by
    change F y - (lam : ℝ) * U y = 0
    rw [hoff y hy, hU₀ y hy, mul_zero, sub_zero]
  have hrep : viscousCubeRep hg j nu hd z hr 0 le_rfl G hG hGD = U := by
    apply (existsUnique_viscousCubeRep hg j nu hd z hr 0 le_rfl G hG hGD).unique
      (viscousCubeRep_spec hg j nu hd z hr 0 le_rfl G hG hGD)
    refine ⟨hU₀, u, hu, hweak.congr_datum ?_⟩
    filter_upwards [hu] with y hy
    rw [hy, zero_mul, sub_zero]
  have hzero := viscousCubeRep_eq_abk_occupation M omega hg hregular z hr 0 le_rfl hG hGD hG₀ hx
  rw [hrep] at hzero
  have hid := abk_occupation_discount_identity M omega hg hregular z hr lam hG hGD hG₀ hx
  dsimp only at hid
  rw [hrep, ← hzero] at hid
  have hmean := abkLivePathLaw_lintegral_exitTime_lt_top M omega hg hregular z hr hx
  have hsub := ae_occupationIntegral_sub lam.property.le hF hscaled hFD hmul (μ := μ) hQ.isOpen hmean
  have hscale (w : ContinuousPath (Vec d)) :
      occupationIntegral Q lam (fun y => (lam : ℝ) * U y) w =
        (lam : ℝ) * occupationIntegral Q lam U w := by
    rw [occupationIntegral, occupationIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    exact mul_left_comm _ _ _
  have hGInt :
      (∫ w, occupationIntegral Q lam G w ∂μ) =
      (∫ w, occupationIntegral Q lam F w ∂μ) -
        (lam : ℝ) * ∫ w, occupationIntegral Q lam U w ∂μ := by
    calc
      _ = ∫ w, occupationIntegral Q lam F w -
          occupationIntegral Q lam (fun y => (lam : ℝ) * U y) w ∂μ := integral_congr_ae hsub
      _ = _ := by
        rw [integral_sub (integrable_occupationIntegral hQ.isOpen lam.property.le hF hFD hmean)
          (integrable_occupationIntegral hQ.isOpen lam.property.le
            hscaled hmul hmean)]
        apply congrArg (fun a : ℝ => (∫ w, occupationIntegral Q lam F w ∂μ) - a)
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall hscale)
  change U x = ∫ w, occupationIntegral Q lam F w ∂μ
  rw [hGInt, sub_add_cancel] at hid
  exact hid.symm

end

end SpontaneousStochasticity.ABKLawTransfer
