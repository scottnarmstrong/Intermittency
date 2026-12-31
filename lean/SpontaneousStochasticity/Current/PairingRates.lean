module

public import SpontaneousStochasticity.Current.HolderExtension
public import SpontaneousStochasticity.Current.DyadicIndex
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.Comparison
import SpontaneousStochasticity.Current.HolderCurrent
import SpontaneousStochasticity.Current.SmoothTests
import SpontaneousStochasticity.Current.StreamTest
import SpontaneousStochasticity.Current.VariableSmoothing
import SpontaneousStochasticity.Current.WeakBounds
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The quantitative comparison with the limiting Hölder functional -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Algsuperdiff.Section4.Support Cellprob Filter Homogenization
open Interfaces Interfaces.Current Interfaces.Occupation Interfaces.Oplimit Interfaces.Twoform
open MeasureTheory Resolvent TopologicalSpace
open scoped Distributions ENNReal Topology

private theorem current_source_norm_of_mass_bound {d : ℕ} {U : Set (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) (v w : ScalarL2 U) {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ENNReal.ofReal (lam * ‖(WithLp.toLp 2 (v, lam⁻¹ • w) : LoadPair U)‖ ^ 2) ≤ B) :
    ‖w‖ ≤ Real.sqrt lam * Real.sqrt B.toReal := by
  let X : LoadPair U := WithLp.toLp 2 (v, lam⁻¹ • w)
  have hm := ENNReal.toReal_mono hB.ne h
  rw [ENNReal.toReal_ofReal (mul_nonneg hlam.le (sq_nonneg _))] at hm
  have hw : ‖w‖ ≤ lam * ‖X‖ := by
    have hh := WithLp.norm_snd_le (α := ScalarL2 U) (β := ScalarL2 U) X
    change ‖lam⁻¹ • w‖ ≤ ‖X‖ at hh
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), ← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hlam).mp hh |>.trans_eq (mul_comm ..)
  have hroot := Real.sqrt_le_sqrt hm
  change Real.sqrt (lam * ‖X‖ ^ 2) ≤ Real.sqrt B.toReal at hroot
  rw [Real.sqrt_mul hlam.le, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hroot
  calc
    ‖w‖ ≤ lam * ‖X‖ := hw
    _ = Real.sqrt lam * (Real.sqrt lam * ‖X‖) := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hlam.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)

private theorem current_smooth_pairing_distance {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict U)] {G : Vec d → Vec d} (hG : Continuous G)
    (hGc : HasCompactSupport G) {alpha K : ℝ} (hα : 0 ≤ alpha) (hK : 0 ≤ K)
    (hHolder : HolderSeminormBoundOn Set.univ alpha K G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ eps > 0, ∀ v z : ScalarL2 U,
      let F := convolutionVec ((current_bump eps).normed volume) G
      |currentSmoothTestPairing v F - currentSmoothTestPairing z F| ≤
        C * ‖v - z‖ * eps ^ (alpha - 1) := by
  obtain ⟨C, hC, hderiv⟩ := current_exists_mollified_divergence_bound hG hα hK hHolder
  let scale := (measureUnivNNReal (volume.restrict U) : ℝ) ^ (2⁻¹ : ℝ)
  have hscale : 0 ≤ scale := by dsimp only [scale]; positivity
  refine ⟨scale * C, mul_nonneg hscale hC, ?_⟩
  intro eps heps v z F
  let div (x : Vec d) := ∑ k : Fin d, fderiv ℝ (fun y => F y k) x (basisVec k)
  have hlp : MemLp div 2 (volume.restrict U) := current_test_divergence_memLp
    (current_convolutionVec_component_smooth hG hGc (current_bump eps))
  have hnorm := current_test_load_norm_le hlp
    (show 0 ≤ C * eps ^ (alpha - 1) by positivity) (hderiv eps heps)
  change |(-(∫ x in U, v x * div x)) - (-(∫ x in U, z x * div x))| ≤ _
  rw [← current_inner_test_load hlp v, ← current_inner_test_load hlp z, neg_sub_neg,
    ← inner_sub_left, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖z - v‖ * ‖hlp.toLp div‖ := norm_inner_le_norm _ _
    _ ≤ ‖v - z‖ * (scale * (C * eps ^ (alpha - 1))) := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = _ := by ring

/-- The Hölder and operator estimates give the two-term quantitative error
between a trial's pairing and the corresponding comparison functional
(`sections/10-currents.tex:340–343`).
Conditional on `e.operator.rate`. -/
theorem currents_comparison_pairing_bound_cond (h_operatorRate : operatorRateLemmaStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {kappa : ℝ} (hkappa : 0 < kappa)
    (cells : ℕ+ → Set (ShellSequence d)) (Acc Aop Astar Adiss : Set (ShellSequence d))
    (hAcc : Closed.isClosedCubeEvent hd hg P Acc) (hAop : Smoothrate.isOperatorRateEvent hg P kappa Acc Aop)
    (hcell : ∀ M, isCurrentsCellEvent hg M (cells M))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss)
    (reverse : Bool) (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
    {beta alpha : ℝ} (hb : 5 * gamma / 8 < beta) (hba : beta < alpha) (ha : alpha < gamma)
    {indices : ℕ → ℕ} (hmono : StrictMono indices) {Kbar : ℝ≥0∞}
    (hKbar : Kbar < ⊤)
    (hindices : ∀ n, cellDyadicFactor hg j (originCube d M.val) (indices n) ≤ Kbar) :
    let sample := if reverse then killedNegateSample j else j
    let Q := SpontaneousStochasticity.triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    let rho := kappa / (24 * (d : ℝ))
    ∀ (Rpos : ℝ → {r : ℝ // 0 < r} → H →L[ℝ] H) (Rzero : ℝ → H →L[ℝ] H),
    (∀ a, ∀ h : 0 < a, ∀ v, isViscousKilledOperator hg sample M a h.le v (Rpos a v)) →
    (∀ a, ∀ h : 0 < a, Closed.isStrongKilledResolventLimit hg sample 0 ((3 : ℝ) ^ M.val) ⟨a, h⟩ (Rzero a)) →
    ∀ S : H →L[ℝ] H,
    Closed.isStrongKilledResolventLimit hg (killedNegateSample sample) 0 ((3 : ℝ) ^ M.val) ⟨lam, hlam⟩ S →
    ∀ (u w : H) (nu : ℕ → {r : ℝ // 0 < r}) (trial : ℕ → DirichletTrial Q),
      IsBoundedEnergyTrialSequence hg sample u w nu trial →
      let Xseq := fun n => (WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2,
        lam⁻¹ • (trial n).2.1.2) : LoadPair (Q : Set (Vec d)))
      let q := twoLoadConjugate (twoLoadOperator lam (Rzero lam) S)
      let B := ⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
        currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2
      ∃ (Z : ℕ → LoadPair (Q : Set (Vec d)))
        (T : ℕ → currentHolderClosure (Q : Set (Vec d)) beta →ₗ[ℝ] ℝ),
        (∀ n, q (Z n) ≤ (B : EReal)) ∧
        (∀ n V F, CurrentTestApproximation (Q : Set (Vec d)) beta V.1 F →
          Tendsto (fun m => currentSmoothTestPairing (WithLp.ofLp (Z n)).1 (F m)) atTop (𝓝 (T n V))) ∧
        ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)),
          ∃ (V : currentHolderClosure (Q : Set (Vec d)) beta) (C : ℝ),
            V.1 = (fun x k => anchoredStream hg sample x i k * psi x) ∧ 0 ≤ C ∧
            ∀ᶠ n in atTop,
              |(∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (V.1 x)) - T n V| ≤
                C * Real.sqrt B.toReal * ((1 + (current_dyadic_index (nu n).1 : ℝ)) ^ 2 *
                  (nu n).1 ^ (rho * (alpha - beta) / 4) + (nu n).1 ^ (rho / 4)) := by
  intro sample Q H rho Rpos Rzero hpos hzero S hS u w nu trial htrial Xseq q B
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) :=
    (killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isFiniteMeasure_restrict_volume
  have hB : B < ⊤ := current_bounded_trial_mass_energy hg sample lam hlam htrial
  have hBT : (B : EReal) < ⊤ := lt_top_iff_ne_top.mpr (fun he =>
    hB.ne (EReal.coe_ennreal_eq_top_iff.mp he))
  have hb0 : 0 ≤ beta := by linarith only [hg.1, hb]
  have hα := lt_of_le_of_lt hb0 hba
  have hb1 : beta ≤ 1 := by linarith only [hba, ha, hg.2]
  let delta := rho / 4
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hδ : 0 < delta := by dsimp only [delta, rho]; positivity
  have hjcell : j.1 ∈ cells M := Set.mem_iInter.mp hj.1.1.1.2 M
  obtain ⟨C0, Z, hq, hclose⟩ := currents_comparison_potentials_cond h_operatorRate
    hd hg P hkappa cells Acc Aop Astar Adiss hAcc hAop hcell j hj reverse M Rpos Rzero hpos hzero lam hlam
    S hS nu trial htrial.1 hB
  obtain ⟨Cg, hCg, hExt⟩ := currents_holder_extension hg cells Aop Astar Adiss j hj reverse M lam hlam
    hb hba ha hmono hKbar hindices
  let T (n : ℕ) := Classical.choose (hExt (Rpos lam) (Rzero lam) S (hpos lam hlam) (hzero lam hlam)
    hS (Z n) ((hq n).trans_lt hBT))
  have hT (n : ℕ) := (Classical.choose_spec (hExt (Rpos lam) (Rzero lam) S (hpos lam hlam)
    (hzero lam hlam) hS (Z n) ((hq n).trans_lt hBT))).1
  refine ⟨Z, T, hq, fun n => (hT n).1, ?_⟩
  intro i psi
  let G := fun x : Vec d => fun k : Fin d => anchoredStream hg sample x i k * psi x
  let eps n := (nu n).1 ^ delta
  have heps (n : ℕ) : 0 < eps n := Real.rpow_pos_of_pos (nu n).2 _
  have capp : CurrentTestApproximation (Q : Set (Vec d)) beta G
      (fun n => convolutionVec ((current_bump (eps n)).normed volume) G) :=
    current_stream_test_approximation hg hb0 hba ha sample i psi eps heps
      (htrial.1.rpow_const_nhds_zero hδ)
  let V : currentHolderClosure (Q : Set (Vec d)) beta := ⟨G, ⟨_, capp⟩⟩
  obtain ⟨hG, hGc, K, hK, hHolder⟩ := current_streamTest_holder hg hα ha sample i psi
  obtain ⟨Cv, hCv, hVisc⟩ := current_viscous_smoothing_bound hg j reverse M (hcell M) hjcell hb hb1 hba
    hK hG hGc hHolder
  obtain ⟨Cs, hCs, hSmooth⟩ := current_smooth_pairing_distance (U := (Q : Set (Vec d))) hG hGc hα.le hK hHolder
  let c₁ := Cv * (1 + Real.sqrt lam)
  let c₂ := Cs * max C0 0
  let a := (d : ℝ) * K
  let b := (d : ℝ) * (2 * K)
  let c₃ := Cg * (a + b)
  refine ⟨V, c₁ + c₂ + c₃, rfl, by dsimp only [c₁, c₂, c₃, a, b]; positivity, ?_⟩
  filter_upwards [hclose, htrial.1.eventually (gt_mem_nhds zero_lt_one)] with n hn hn1
  let e := eps n
  let F := convolutionVec ((current_bump e).normed volume) G
  let depth := current_dyadic_index (nu n).1
  let scale := (1 + (depth : ℝ)) ^ 2
  let R := Real.sqrt B.toReal
  let v := (trial n).1.toH1Function.toScalarL2
  let z := (WithLp.ofLp (Z n)).1
  let A (W : Vec d → Vec d) := ∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (W x)
  have hscale : 1 ≤ scale := by
    dsimp only [scale]
    exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hscale0 : 0 ≤ scale := zero_le_one.trans hscale
  have hepow (p : ℝ) : 0 ≤ e ^ p := Real.rpow_nonneg (heps n).le p
  have hA0 : 0 ≤ a := by dsimp only [a]; positivity
  have hB0 : 0 ≤ b := by dsimp only [b]; positivity
  have he1 : e ≤ 1 := Real.rpow_le_one (nu n).2.le hn1.le hδ.le
  have hmass := le_iSup (fun n => ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
    currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2) n
  have hE : currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2 ≤ B :=
    (le_add_left le_rfl).trans hmass
  have hw := current_source_norm_of_mass_bound hlam v (trial n).2.1.2 hB ((le_self_add).trans hmass)
  have hv : |A G - A F| ≤ c₁ * R * (scale * e ^ (alpha - beta)) := by
    rw [abs_sub_comm]
    refine (hVisc (nu n) hn1.le (trial n) B hB hE e (heps n) he1).trans ?_
    have h := add_le_add (le_refl R) hw
    calc
      _ ≤ Cv * (R + Real.sqrt lam * R) * (scale * e ^ (alpha - beta)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hCv) (mul_nonneg hscale0 (hepow _))
      _ = _ := by dsimp only [c₁]; ring
  have hvs : ‖v - z‖ ≤ (max C0 0 * R) * (nu n).1 ^ (rho / 2) := by
    have hfst : ‖v - z‖ ≤ ‖Xseq n - Z n‖ :=
      WithLp.norm_fst_le (α := H) (β := H) (Xseq n - Z n)
    exact hfst.trans (hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)) (Real.rpow_nonneg (nu n).2.le _)))
  have hs : |A F - currentSmoothTestPairing z F| ≤ c₂ * R * (nu n).1 ^ delta := by
    have heq : A F = currentSmoothTestPairing v F := current_smooth_gradient_pairing Q.isOpen.measurableSet
      (trial n).1 (fun k => capp.1 n k)
    rw [heq]
    refine (hSmooth e (heps n) v z).trans ?_
    calc
      _ ≤ Cs * ((max C0 0 * R) * (nu n).1 ^ (rho / 2)) * e ^ (alpha - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvs hCs) (Real.rpow_nonneg (heps n).le _)
      _ = c₂ * R * (nu n).1 ^ (delta * (1 + alpha)) := by
        dsimp only [e, eps, c₂]
        rw [← Real.rpow_mul (nu n).2.le]
        calc
          _ = Cs * max C0 0 * R * ((nu n).1 ^ (rho / 2) * (nu n).1 ^ (delta * (alpha - 1))) := by ring
          _ = _ := by rw [← Real.rpow_add (nu n).2]; congr 2; dsimp only [delta]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (nu n).2 hn1.le (by nlinarith only [mul_nonneg hδ.le hα.le]))
        (by dsimp only [c₂, R]; positivity)
  have hqreal : (q (Z n)).toReal ≤ B.toReal := by
    by_cases h : q (Z n) = ⊥
    · simp [h, ENNReal.toReal_nonneg]
    exact (EReal.toReal_le_toReal (hq n) h hBT.ne).trans_eq EReal.toReal_coe_ennreal
  let FV : currentHolderClosure (Q : Set (Vec d)) beta :=
    ⟨F, ⟨fun _ => F, current_const_test_approximation (capp.1 n)⟩⟩
  have hTF : T n FV = currentSmoothTestPairing z F :=
    tendsto_nhds_unique ((hT n).1 FV _ (current_const_test_approximation (capp.1 n))) tendsto_const_nhds
  obtain ⟨hSup, hOsc⟩ := current_smoothed_test_error hG hK hb0 hba hHolder (heps n)
  have hTest : CurrentTestBounds (Q : Set (Vec d)) beta (a * e ^ alpha) (b * e ^ (alpha - beta)) (FV - V).1 :=
    ⟨fun x _ => hSup x, fun x _ y _ => hOsc x y⟩
  have ht := (hT n).2.1 _ _ _ (mul_nonneg hA0 (hepow _)) (mul_nonneg hB0 (hepow _)) hTest
  change |T n (FV - V)| ≤ _ at ht
  rw [map_sub, hTF] at ht
  have hHolderErr : |currentSmoothTestPairing z F - T n V| ≤ c₃ * R * e ^ (alpha - beta) := by
    refine ht.trans ?_
    have hp := Real.rpow_le_rpow_of_exponent_ge (heps n) he1 (sub_le_self alpha hb0)
    calc
      _ ≤ Cg * R * (a * e ^ (alpha - beta) + b * e ^ (alpha - beta)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqreal) hCg)
          (add_le_add (mul_le_mul_of_nonneg_left hp hA0) le_rfl)
          (add_nonneg (mul_nonneg hA0 (hepow _)) (mul_nonneg hB0 (hepow _))) (by dsimp only [R]; positivity)
      _ = _ := by dsimp only [c₃]; ring
  have hExp : e ^ (alpha - beta) = (nu n).1 ^ (rho * (alpha - beta) / 4) := by
    dsimp only [e, eps, delta]
    rw [← Real.rpow_mul (nu n).2.le]
    congr 1
    ring
  let E := scale * e ^ (alpha - beta)
  let E' := (nu n).1 ^ delta
  have hE0 : 0 ≤ E := mul_nonneg hscale0 (hepow _)
  have hE' : 0 ≤ E' := Real.rpow_nonneg (nu n).2.le _
  have hEsub : e ^ (alpha - beta) ≤ E :=
    le_mul_of_one_le_left (Real.rpow_nonneg (heps n).le _) hscale
  have hh : A G - T n V =
      (A G - A F) + (A F - currentSmoothTestPairing z F) + (currentSmoothTestPairing z F - T n V) := by abel
  change |A G - T n V| ≤ (c₁ + c₂ + c₃) * R * (scale * (nu n).1 ^ (rho * (alpha - beta) / 4) + E')
  rw [hh, ← hExp]
  have hsum := (abs_add_le ((A G - A F) + (A F - currentSmoothTestPairing z F))
    (currentSmoothTestPairing z F - T n V)).trans
    (add_le_add (abs_add_le (A G - A F) (A F - currentSmoothTestPairing z F)) le_rfl)
  refine hsum.trans ((add_le_add (add_le_add hv hs) (hHolderErr.trans
    (mul_le_mul_of_nonneg_left hEsub (by dsimp only [c₃, a, b, R]; positivity)))).trans ?_)
  change c₁ * R * E + c₂ * R * E' + c₃ * R * E ≤ (c₁ + c₂ + c₃) * R * (E + E')
  have hp₁ : 0 ≤ c₁ * R * E' := by dsimp only [c₁, R]; positivity
  have hp₂ : 0 ≤ c₂ * R * E := by dsimp only [c₂, R]; positivity
  have hp₃ : 0 ≤ c₃ * R * E' := by dsimp only [c₃, a, b, R]; positivity
  linarith only [show (c₁ + c₂ + c₃) * R * (E + E') =
    c₁ * R * E + c₂ * R * E' + c₃ * R * E + c₁ * R * E' + c₂ * R * E + c₃ * R * E' by ring,
    hp₁, hp₂, hp₃]

end SpontaneousStochasticity.Current
