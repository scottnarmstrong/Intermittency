module

public import SpontaneousStochasticity.Current.HolderClosure
import SpontaneousStochasticity.Current.SmoothTests

/-! # Extension of the smooth gradient pairing to the Hölder closure -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization MeasureTheory Resolvent
open scoped ENNReal Topology

variable {d : ℕ} {U : Set (Vec d)} {beta C : ℝ} {u : ScalarL2 U}

/-- The smooth test pairing of a zero-extended scalar potential with its
distributional gradient. -/
@[expose] noncomputable def currentSmoothTestPairing (u : ScalarL2 U) (F : Vec d → Vec d) : ℝ :=
  -(∫ x in U, u x * ∑ k : Fin d, fderiv ℝ (fun y => F y k) x (basisVec k))

private theorem current_smooth_test_pairing_sub
    {F G : Vec d → Vec d}
    (hF : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k))
    (hG : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x k) ∧ HasCompactSupport (fun x => G x k)) :
    currentSmoothTestPairing u (F - G) = currentSmoothTestPairing u F - currentSmoothTestPairing u G := by
  let f (x : Vec d) := u x * ∑ k : Fin d, fderiv ℝ (fun y => F y k) x (basisVec k)
  let g (x : Vec d) := u x * ∑ k : Fin d, fderiv ℝ (fun y => G y k) x (basisVec k)
  have hf : Integrable f (volume.restrict U) := (Lp.memLp u).integrable_mul
    (current_test_divergence_memLp hF)
  have hg : Integrable g (volume.restrict U) := (Lp.memLp u).integrable_mul
    (current_test_divergence_memLp hG)
  calc
    currentSmoothTestPairing u (F - G) = -(∫ x in U, (f - g) x) := by
      unfold currentSmoothTestPairing
      congr 1
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      have h (k : Fin d) : fderiv ℝ (fun y => F y k - G y k) x =
          fderiv ℝ (fun y => F y k) x - fderiv ℝ (fun y => G y k) x :=
        fderiv_fun_sub ((hF k).1.differentiable (by simp) x) ((hG k).1.differentiable (by simp) x)
      simp only [f, g, Pi.sub_apply, h, sub_apply, Finset.sum_sub_distrib, mul_sub]
    _ = _ := by
      change -(∫ x in U, f x - g x) = -(∫ x in U, f x) - -(∫ x in U, g x)
      rw [integral_sub hf hg]
      ring

private theorem current_smooth_test_pairing_smul (c : ℝ)
    {F : Vec d → Vec d} (hF : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k)) :
    currentSmoothTestPairing u (c • F) = c * currentSmoothTestPairing u F := by
  unfold currentSmoothTestPairing
  rw [mul_neg, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have h (k : Fin d) : fderiv ℝ (fun y => (c • F) y k) x = c • fderiv ℝ (fun y => F y k) x :=
    fderiv_const_smul ((hF k).differentiable (by simp) x) c
  simp only [h, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem current_smooth_test_pairing_add
    {F G : Vec d → Vec d}
    (hF : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k))
    (hG : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => G x k) ∧ HasCompactSupport (fun x => G x k)) :
    currentSmoothTestPairing u (F + G) = currentSmoothTestPairing u F + currentSmoothTestPairing u G := by
  have hneg (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => (-G) x k) ∧ HasCompactSupport (fun x => (-G) x k) :=
    ⟨(hG k).1.neg, (hG k).2.neg⟩
  have hs : currentSmoothTestPairing u (-G) = -currentSmoothTestPairing u G := by
    simpa only [neg_one_smul, neg_one_mul] using current_smooth_test_pairing_smul (u := u) (-1) (fun k => (hG k).1)
  have hh := current_smooth_test_pairing_sub (u := u) hF hneg
  rwa [sub_neg_eq_add, hs, sub_neg_eq_add] at hh

private theorem current_test_pairing_cauchy
    (hC : 0 ≤ C)
    (hbound : ∀ (F : Vec d → Vec d),
      (∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k)) →
      ∀ A L : ℝ, 0 ≤ A → 0 ≤ L → CurrentTestBounds U beta A L F →
        |currentSmoothTestPairing u F| ≤ C * (A + L))
    {V : Vec d → Vec d} {F G : ℕ → Vec d → Vec d}
    (hF : CurrentTestApproximation U beta V F) (hG : CurrentTestApproximation U beta V G) :
    ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, dist (currentSmoothTestPairing u (F n))
      (currentSmoothTestPairing u (G m)) < eps := by
  intro eps heps
  let a := eps / (8 * (1 + C))
  have ha : 0 < a := div_pos heps (by positivity)
  have hc : C * (a + a + (a + a)) < eps := by
    have hc' : C * a ≤ eps / 8 := by
      dsimp only [a]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [heps]
    linarith only [hc', heps]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hF.2 a ha).and (hG.2 a ha))
  refine ⟨N, fun n hn m hm => ?_⟩
  have hb := (hN n hn).1.sub (hN m hm).2
  rw [sub_sub_sub_cancel_right] at hb
  have hh := hbound (F n - G m) (fun k => ⟨(hF.1 n k).1.sub (hG.1 m k).1,
    (hF.1 n k).2.sub (hG.1 m k).2⟩) (a + a) (a + a) (by positivity) (by positivity) hb
  rw [Real.dist_eq, ← current_smooth_test_pairing_sub (hF.1 n) (hG.1 m)]
  exact hh.trans_lt hc

private theorem current_test_pairing_limit
    (hC : 0 ≤ C)
    (hbound : ∀ (F : Vec d → Vec d),
      (∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k)) →
      ∀ A L : ℝ, 0 ≤ A → 0 ≤ L → CurrentTestBounds U beta A L F →
        |currentSmoothTestPairing u F| ≤ C * (A + L))
    (V : currentHolderClosure U beta) :
    ∃! v : ℝ, ∀ F, CurrentTestApproximation U beta V.1 F →
      Tendsto (fun n => currentSmoothTestPairing u (F n)) atTop (𝓝 v) := by
  obtain ⟨F, hF⟩ := V.2
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr (current_test_pairing_cauchy hC hbound hF hF))
  refine ⟨v, ?_, fun w hw => tendsto_nhds_unique (hw F hF) hv⟩
  intro G hG
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨N, hN⟩ := current_test_pairing_cauchy hC hbound hG hF (eps / 2) (half_pos heps)
  filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp hv (eps / 2) (half_pos heps)] with n hn hvn
  have h := dist_triangle (currentSmoothTestPairing u (G n)) (currentSmoothTestPairing u (F n)) v
  linarith only [h, hN n hn n hn, hvn]

/-- A bounded zero-extended gradient pairing extends uniquely to the sequential
Hölder closure. The characterization gives the extension on every approximating
sequence, including the constant sequence for smooth tests. -/
theorem current_exists_unique_holder_test_functional
    (hC : 0 ≤ C)
    (hbound : ∀ (F : Vec d → Vec d),
      (∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x => F x k) ∧ HasCompactSupport (fun x => F x k)) →
      ∀ A L : ℝ, 0 ≤ A → 0 ≤ L → CurrentTestBounds U beta A L F →
        |currentSmoothTestPairing u F| ≤ C * (A + L)) :
    ∃! T : currentHolderClosure U beta →ₗ[ℝ] ℝ,
      (∀ V F, CurrentTestApproximation U beta V.1 F →
        Tendsto (fun n => currentSmoothTestPairing u (F n)) atTop (𝓝 (T V))) ∧
      ∀ V A L, 0 ≤ A → 0 ≤ L → CurrentTestBounds U beta A L V.1 → |T V| ≤ C * (A + L) := by
  let value (V : currentHolderClosure U beta) :=
    Classical.choose (current_test_pairing_limit hC hbound V)
  have hvalue (V : currentHolderClosure U beta) (F : ℕ → Vec d → Vec d)
      (hF : CurrentTestApproximation U beta V.1 F) :
      Tendsto (fun n => currentSmoothTestPairing u (F n)) atTop (𝓝 (value V)) :=
    (Classical.choose_spec (current_test_pairing_limit hC hbound V)).1 F hF
  let T : currentHolderClosure U beta →ₗ[ℝ] ℝ :=
    { toFun := value
      map_add' := fun V W => by
        obtain ⟨F, hF⟩ := V.2
        obtain ⟨G, hG⟩ := W.2
        exact tendsto_nhds_unique (hvalue (V + W) _ (hF.add hG))
          (((hvalue V F hF).add (hvalue W G hG)).congr fun n =>
            (current_smooth_test_pairing_add (hF.1 n) (hG.1 n)).symm)
      map_smul' := fun c V => by
        obtain ⟨F, hF⟩ := V.2
        exact tendsto_nhds_unique (hvalue (c • V) _ (hF.smul c))
          (((hvalue V F hF).const_mul c).congr fun n =>
            (current_smooth_test_pairing_smul c (fun k => (hF.1 n k).1)).symm) }
  refine ⟨T, ⟨hvalue, ?_⟩, ?_⟩
  · intro V A L hA hL hV
    obtain ⟨F, hF⟩ := V.2
    have hε (eps : ℝ) (heps : 0 < eps) : |T V| ≤ C * (A + L + 2 * eps) := by
      apply le_of_tendsto (hvalue V F hF).abs
      filter_upwards [hF.2 eps heps] with n hn
      have hh := hV.add hn
      rw [show V.1 + (F n - V.1) = F n by abel] at hh
      refine (hbound (F n) (hF.1 n) (A + eps) (L + eps) (by positivity) (by positivity) hh).trans_eq ?_
      ring
    have hlim : Tendsto (fun eps : ℝ => C * (A + L + 2 * eps)) (𝓝[>] (0 : ℝ))
        (𝓝 (C * (A + L))) := by
      have hh : Continuous (fun eps : ℝ => C * (A + L + 2 * eps)) :=
        (continuous_const.add (continuous_id.const_mul (2 : ℝ))).const_mul C
      simpa only [mul_zero, add_zero] using (hh.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun e he => hε e he)
  · intro S hS
    ext V
    obtain ⟨F, hF⟩ := V.2
    exact tendsto_nhds_unique (hS.1 V F hF) (hvalue V F hF)

end SpontaneousStochasticity.Current
