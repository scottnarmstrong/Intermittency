module

public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Current.Mollification
import SpontaneousStochasticity.Current.RecoveryLimits
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.TestPairing
import Mathlib.Analysis.Calculus.MeanValue

/-! # The distribution determined by the intrinsic mollified pairing -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Support Cellprob Filter Homogenization Interfaces.Current
open MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

variable {d : ℕ}

private theorem current_uniform_product_test_bound {e : Vec d → Vec d} {f : Vec d → ℝ}
    {A K D beta : ℝ} (hD : 0 ≤ D)
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (hes : ∀ x, ‖e x‖ ≤ A)
    (he : HolderSeminormBoundOn Set.univ beta K e)
    (hf : ∀ x, ‖f x‖ ≤ D) (hlip : ∀ x y, ‖f x - f y‖ ≤ D * ‖x - y‖) :
    (∀ x, ‖f x • e x‖ ≤ D * A) ∧
      HolderSeminormBoundOn Set.univ beta ((K + 2 * A) * D) (fun x => f x • e x) := by
  refine ⟨fun x => by rw [norm_smul]; exact mul_le_mul (hf x) (hes x) (norm_nonneg _) hD,
    fun x _ y _ => ?_⟩
  have hf' : ‖f x - f y‖ ≤ 2 * D * ‖x - y‖ ^ beta := by
    by_cases h : ‖x - y‖ ≤ 1
    · have hsmall : ‖x - y‖ ≤ ‖x - y‖ ^ beta := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hbeta hbeta'
      refine (hlip x y).trans ?_
      calc
        _ ≤ D * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_left hsmall hD
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hlarge : 1 ≤ ‖x - y‖ ^ beta := Real.one_le_rpow (le_of_not_ge h) hbeta
      exact (norm_sub_le _ _).trans ((add_le_add (hf x) (hf y)).trans (by
        rw [← two_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ 2 * D)))
  have hsplit : f x • e x - f y • e y = f x • (e x - e y) + (f x - f y) • e y := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h₁ := mul_le_mul (hf x) (he x (Set.mem_univ _) y (Set.mem_univ _))
    (norm_nonneg _) hD
  have h₂ := mul_le_mul hf' (hes y) (norm_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem current_test_norm_lipschitz_bound {K : Compacts (Vec d)}
    (f : 𝓓_{K}(Vec d, ℝ)) :
    let D := (ContDiffMapSupportedIn.supSeminorm ℝ (Vec d) ℝ ⊤ K 1) f
    (∀ x, ‖f x‖ ≤ D) ∧ ∀ x y, ‖f x - f y‖ ≤ D * ‖x - y‖ := by
  intro D
  have hD (k : ℕ) (hk : k ≤ 1) : ContDiffMapSupportedIn.seminorm ℝ (Vec d) ℝ ⊤ K k f ≤ D :=
    (Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ (Vec d) ℝ ⊤ K)
      (Finset.mem_Iic.mpr hk))) f
  have hval (x : Vec d) : ‖f x‖ ≤ D :=
    (ContDiffMapSupportedIn.norm_apply_le_seminorm (𝕜 := ℝ) (f := f) (x := x)).trans (hD 0 (by decide))
  refine ⟨hval, ?_⟩
  intro x y
  have hnn : 0 ≤ D := apply_nonneg _ _
  have hnorm (x : Vec d) : ‖fderiv ℝ (⇑f) x‖ ≤ D := by
    rw [← norm_iteratedFDeriv_one]
    exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top
      (𝕜 := ℝ) (f := f) (x := x)).trans (hD 1 le_rfl)
  let c : ℝ≥0 := ⟨D, hnn⟩
  have hl := lipschitzWith_of_nnnorm_fderiv_le (C := c) (f.contDiff.differentiable (by simp))
    (fun z => NNReal.coe_le_coe.mp (hnorm z))
  change dist (f x) (f y) ≤ (c : ℝ) * dist x y
  exact hl.dist_le_mul x y

private theorem current_pairings_linear {Q : Opens (Vec d)} (trial : ℕ → DirichletTrial Q) (i : Fin d)
    {F : 𝓓((⊤ : Opens (Vec d)), ℝ) → ℝ}
    (hF : ∀ psi, Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x)
      atTop (𝓝 (F psi))) :
    (∀ psi phi, F (psi + phi) = F psi + F phi) ∧ (∀ c : ℝ, ∀ psi, F (c • psi) = c * F psi) := by
  let mu := volume.restrict (Q : Set (Vec d))
  have hint (n : ℕ) (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
      Integrable (fun x => (trial n).2.1.1 x i * phi x) mu := by
    have hl := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp (trial n).2.1.1
    have hphi : MemLp (⇑phi) 2 mu :=
      phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
    exact hl.integrable_mul hphi
  constructor
  · intro psi phi
    apply tendsto_nhds_unique (hF (psi + phi))
    apply ((hF psi).add (hF phi)).congr
    intro n
    exact (integral_add (hint n psi) (hint n phi)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x => (mul_add _ _ _).symm))
  · intro c psi
    apply tendsto_nhds_unique (hF (c • psi))
    apply ((hF psi).const_mul c).congr
    intro n
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change c * ((trial n).2.1.1 x i * psi x) = (trial n).2.1.1 x i * (c * psi x)
      ring)

private theorem current_local_distribution_bound {gamma : ℝ} [NeZero d]
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (reverse : Bool)
    (M : ℕ+) (indices : ℕ → ℕ) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let sample := if reverse then killedNegateSample j else j
    ∀ (w : ScalarL2 (Q : Set (Vec d))) (trial : ℕ → DirichletTrial Q) (B : ℝ≥0∞),
      B < ⊤ →
      Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) →
      (∀ᶠ n in atTop, currentEnergy hg sample (cellDyadicViscosity (indices n))
        (trial n).1.toH1Function (trial n).2 ≤ B) →
      Tendsto (fun n => eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
        2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) →
      ∀ (i : Fin d) (value : 𝓓((⊤ : Opens (Vec d)), ℝ) → ℝ),
      (∀ psi, Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x)
        atTop (𝓝 (value psi))) → ∀ (K : Compacts (Vec d)),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓓_{K}(Vec d, ℝ),
        ‖value (TestFunction.ofSupportedIn (Set.subset_univ _) f)‖ ≤
          C * (ContDiffMapSupportedIn.supSeminorm ℝ (Vec d) ℝ ⊤ K 1) f := by
  intro Q sample w trial B hB hw hE hres i value hvalue K
  obtain ⟨radius, hradius⟩ := K.isCompact.isBounded.subset_ball (0 : Vec d)
  let e := 2 * max radius 1
  have he : 0 < e := by dsimp only [e]; exact mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_right ..))
  let bump := current_bump (d := d) e
  let cutoff : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨⇑bump, bump.contDiff, bump.hasCompactSupport, Set.subset_univ _⟩
  have hcut (x : Vec d) (hx : x ∈ (K : Set (Vec d))) : cutoff x = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    have h := mem_ball_zero_iff.mp (hradius hx)
    change ‖x‖ ≤ (current_bump (d := d) e).rIn
    rw [current_bump, dite_eq_left he]
    exact h.le.trans (by dsimp only [e]; rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num)]; exact le_max_left ..)
  let W := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * cutoff x
  let beta := 3 * gamma / 4
  have hb : 0 ≤ beta := by dsimp only [beta]; linarith only [hg.1]
  have hb' : beta ≤ 1 := by dsimp only [beta]; linarith only [hg.2]
  obtain ⟨hW, hcompact, L, hL, hosc⟩ := current_streamTest_holder hg (beta := beta)
    (by dsimp only [beta]; linarith only [hg.1]) (by dsimp only [beta]; linarith only [hg.1])
    sample i cutoff
  obtain ⟨A0, hA0⟩ := hcompact.exists_bound_of_continuous hW
  let A := max A0 0
  have hA : 0 ≤ A := le_max_right .. 
  obtain ⟨C0, hC0, hholder⟩ := current_exists_gradient_pairing_bound (d := d) hg M (beta := beta)
    (by dsimp only [beta]; linarith only [hg.1]) hb'
  let C1 := C0 * (Real.sqrt Kbar.toReal * Real.sqrt B.toReal + Kbar.toReal * (‖w‖ + 1))
  refine ⟨C1 * (d : ℝ) * (A + (L + 2 * A)), by dsimp only [C1]; positivity, fun f => ?_⟩
  let psi : 𝓓((⊤ : Opens (Vec d)), ℝ) := TestFunction.ofSupportedIn (Set.subset_univ _) f
  let Wtest := fun x : Vec d => fun k => anchoredStream hg sample x i k * psi x
  let D := (ContDiffMapSupportedIn.supSeminorm ℝ (Vec d) ℝ ⊤ K 1) f
  have hD : 0 ≤ D := apply_nonneg _ _
  have hEq : Wtest = fun x => f x • W x := by
    funext x k
    by_cases hx : x ∈ (K : Set (Vec d))
    · change anchoredStream hg sample x i k * f x = f x * (anchoredStream hg sample x i k * cutoff x)
      rw [hcut x hx, mul_one, mul_comm]
    · have hz : f x = (0 : ℝ) := f.zero_on_compl hx
      change anchoredStream hg sample x i k * f x = f x * (anchoredStream hg sample x i k * cutoff x)
      rw [hz, mul_zero, zero_mul]
  have hcont : Continuous Wtest := by rw [hEq]; exact f.contDiff.continuous.smul hW
  obtain ⟨habs, hholder'⟩ := current_uniform_product_test_bound hD hb hb'
    (fun x => (hA0 x).trans (le_max_left ..)) hosc
    (current_test_norm_lipschitz_bound f).1 (current_test_norm_lipschitz_bound f).2
  have hnormw : ∀ᶠ n in atTop, ‖(trial n).2.1.2‖ ≤ ‖w‖ + 1 :=
    (hw.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))).mono fun _ hn => hn.le
  have hbound : ∀ᶠ n in atTop, |∫ x in (Q : Set (Vec d)),
      vecDot ((trial n).1.toH1Function.grad x) (Wtest x)| ≤ C1 * (d : ℝ) * (A + (L + 2 * A)) * D := by
    filter_upwards [hE, hnormw] with n hen hwn
    let Kn := (cellDyadicFactor hg j (originCube d M.val) (indices n)).toReal
    have hKn : Kn ≤ Kbar.toReal := ENNReal.toReal_mono hKbar.ne (hindices n)
    have hnufin := (hindices n).trans_lt hKbar
    have hnu : (cellDyadicViscosity (indices n)).1 / 2 ≤ (cellDyadicViscosity (indices n)).1 :=
      div_le_self (cellDyadicViscosity (indices n)).2.le (by norm_num)
    have hsup (x : Vec d) : ‖HilbertVec.ofVec (Wtest x)‖ ≤ (d : ℝ) * (D * A) := by
      rw [hEq]
      exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (habs x) (Nat.cast_nonneg _))
    have hosc' (x y : Vec d) : ‖HilbertVec.ofVec (Wtest x - Wtest y)‖ ≤
        (d : ℝ) * ((L + 2 * A) * D) * ‖HilbertVec.ofVec (x - y)‖ ^ beta := by
      rw [hEq]
      refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (hholder' x (Set.mem_univ _) y (Set.mem_univ _)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (HilbertVec.norm_le_norm_ofVec _) hb) (by positivity))
    have ht := hholder j reverse (indices n) hnufin (cellDyadicViscosity (indices n))
      hnu le_rfl (trial n) Wtest hcont.continuousOn ((d : ℝ) * (D * A)) ((d : ℝ) * ((L + 2 * A) * D))
      (by positivity) (by positivity) (fun x _ => hsup x) (fun x _ y _ => hosc' x y)
    have h1 := mul_le_mul (Real.sqrt_le_sqrt hKn)
      (Real.sqrt_le_sqrt (ENNReal.toReal_mono hB.ne hen)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul hKn hwn (norm_nonneg _) ENNReal.toReal_nonneg
    refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0)
      (by positivity)).trans_eq ?_)
    dsimp only [C1]
    ring
  have herr := current_residual_pairing_tendsto_zero hg sample trial hres i psi
  have hp := (hvalue psi).sub herr
  rw [sub_zero] at hp
  have hp' : Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
      vecDot ((trial n).1.toH1Function.grad x) (Wtest x)) atTop (𝓝 (value psi)) := by
    refine hp.congr fun n => ?_
    change _ - (_ - (∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (Wtest x))) = _
    exact sub_sub_cancel _ _
  simpa only [Real.norm_eq_abs] using le_of_tendsto hp'.abs hbound

private noncomputable def current_distribution_from_pairings
    (value : 𝓓((⊤ : Opens (Vec d)), ℝ) → ℝ)
    (hadd : ∀ f g, value (f + g) = value f + value g)
    (hsmul : ∀ c : ℝ, ∀ f, value (c • f) = c * value f)
    (hlocal : ∀ K : Compacts (Vec d), ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓓_{K}(Vec d, ℝ),
      ‖value (TestFunction.ofSupportedIn (Set.subset_univ _) f)‖ ≤
        C * (ContDiffMapSupportedIn.supSeminorm ℝ (Vec d) ℝ ⊤ K 1) f) :
    𝓓'((⊤ : Opens (Vec d)), ℝ) :=
  TestFunction.limitCLM ℝ value
    (fun K hK => ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
      (fun f => value (TestFunction.ofSupportedIn hK f))
      (fun f g => by
        change value (TestFunction.ofSupportedIn hK f + TestFunction.ofSupportedIn hK g) = _
        exact hadd _ _) (fun c f => by
        change value (c • TestFunction.ofSupportedIn hK f) = c * value (TestFunction.ofSupportedIn hK f)
        exact hsmul c _)
      (by
        obtain ⟨C, hC, hbound⟩ := hlocal K
        exact ⟨Finset.Iic 1, C, hC, hbound⟩))
    (fun _ _ _ => rfl)

private theorem current_distribution_from_pairings_apply
    (value : 𝓓((⊤ : Opens (Vec d)), ℝ) → ℝ) (hadd hsmul hlocal)
    (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    current_distribution_from_pairings value hadd hsmul hlocal psi = value psi := rfl

/-- A bounded dyadic recovery sequence defines an intrinsic distribution,
independent of the chosen normalized bumps. -/
theorem current_exists_intrinsic_current {gamma : ℝ} [NeZero d]
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (reverse : Bool)
    (M : ℕ+) (indices : ℕ → ℕ) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let sample := if reverse then killedNegateSample j else j
    ∀ (u w : ScalarL2 (Q : Set (Vec d))) (trial : ℕ → DirichletTrial Q) (B : ℝ≥0∞),
      B < ⊤ →
      Tendsto (fun n => (trial n).1.toH1Function.toScalarL2) atTop (𝓝 u) →
      Tendsto (fun n => (trial n).2.1.2) atTop (𝓝 w) →
      (∀ᶠ n in atTop, currentEnergy hg sample (cellDyadicViscosity (indices n))
        (trial n).1.toH1Function (trial n).2 ≤ B) →
      Tendsto (fun n => eLpNorm (currentResidual hg sample (trial n).1.toH1Function (trial n).2)
        2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) →
      ∃ J, isLimitCurrent hg sample u J ∧ IsCurrentLimit trial J := by
  intro Q sample u w trial B hB hv hw hE hres
  classical
  have htend (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :=
    current_bounded_dyadic_pairing_limit hg j reverse M indices hKbar hindices
      u w trial B hB hv hw hE hres i psi
  have huniq (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
      ∃! c, Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x) atTop (𝓝 c) := by
    obtain ⟨r, _, hr⟩ := htend i psi
    exact ⟨r, hr, fun t ht => tendsto_nhds_unique ht hr⟩
  let value i psi := Classical.choose (huniq i psi)
  have hvalue (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
      Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x) atTop (𝓝 (value i psi)) :=
    (Classical.choose_spec (huniq i psi)).1
  have hlocal (i : Fin d) := current_local_distribution_bound hg j reverse M indices
    hKbar hindices w trial B hB hw hE hres i (value i) (hvalue i)
  have hl (i : Fin d) := current_pairings_linear trial i (hvalue i)
  let J (i : Fin d) := current_distribution_from_pairings (value i) (hl i).1 (hl i).2 (hlocal i)
  have hJ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)) : J i psi = value i psi :=
    current_distribution_from_pairings_apply ..
  refine ⟨J, ?_, ?_⟩
  · intro i psi bump hbump
    obtain ⟨c, hmol, hlim⟩ := htend i psi
    have he := tendsto_nhds_unique hlim (hvalue i psi)
    rw [hJ, ← he]
    exact hmol bump hbump
  · intro i psi
    rw [hJ]
    exact hvalue i psi

end SpontaneousStochasticity.Current
