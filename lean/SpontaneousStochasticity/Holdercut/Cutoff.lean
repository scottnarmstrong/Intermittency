module

public import SpontaneousStochasticity.Holdercut.Approximation
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Holdercut.Limit
import SpontaneousStochasticity.Trace.Density

/-! # Appendix B Hölder estimates at finite and infinite cutoffs -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Filter Set
open SpontaneousStochasticity.Classical
open Algsuperdiff.Section4.Support
open scoped ENNReal Topology

variable {d : ℕ}

private theorem half_holder_dist {Q : Set (Vec d)} {g : Vec d → Vec d}
    (hg : holdercutDataSeminorm Q g < ∞) {x z : Vec d} (hx : x ∈ Q) (hz : z ∈ Q) :
    dist (g x) (g z) ≤ (holdercutDataSeminorm Q g).toReal * euclideanDist x z ^ (1 / 2 : ℝ) := by
  by_cases he : x = z
  · subst z
    rw [dist_self]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have hd : 0 < euclideanDist x z := by
    rw [euclideanDist_eq_norm_sub_ofVec, norm_pos_iff, sub_ne_zero]
    exact fun h => he (by
      simpa only [HilbertVec.toVec_ofVec] using congrArg HilbertVec.toVec h)
  have he₁ : ENNReal.ofReal (euclideanDist (g x) (g z) / euclideanDist x z ^ (1 / 2 : ℝ)) ≤
      holdercutDataSeminorm Q g := by
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le z (le_iSup_of_le hz
      (le_iSup_of_le he le_rfl))))
  have he₂ := ENNReal.toReal_mono hg.ne he₁
  rw [ENNReal.toReal_ofReal (div_nonneg (euclideanDist_nonneg _ _)
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))] at he₂
  rw [dist_eq_norm]
  exact ((HilbertVec.norm_le_norm_ofVec (g x - g z)).trans_eq
    (euclideanNorm_eq_norm_ofVec _).symm).trans
      ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp he₂)

private theorem half_holder_memVectorL2 {y : Vec d} {r : ℝ} (hr : 0 < r)
    {g : Vec d → Vec d} (hg : holdercutDataSeminorm (openCube y r) g < ∞) :
    MemVectorL2 (openCube y r) g := by
  let Q := openCube y r
  let H := (holdercutDataSeminorm Q g).toReal
  have hQ := Trace.trace_openCube_domain y r
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hy : y ∈ Q := by
    rw [show Q = openCube y r from rfl, openCube_eq_supBall y hr]
    exact Metric.mem_ball_self (half_pos hr)
  have hcont : ContinuousOn g Q := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hc : Continuous (fun z : Vec d => H * euclideanDist z x ^ (1 / 2 : ℝ)) := by
      simp only [euclideanDist_eq_norm_sub_ofVec]
      have hnorm := ((HilbertVec.continuousLinearEquivVec d).symm.continuous.sub
        (continuous_const : Continuous (fun _ : Vec d => HilbertVec.ofVec x))).norm
      exact continuous_const.mul (hnorm.rpow_const (by intro; right; norm_num))
    have hz : euclideanDist x x = 0 := by rw [euclideanDist_eq_norm_sub_ofVec, sub_self, norm_zero]
    have ht := hc.continuousAt.continuousWithinAt (s := Q) (x := x).tendsto
    simp only [hz, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at ht
    have hmem : ∀ᶠ z in 𝓝[Q] x, z ∈ Q := self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => dist_nonneg)
      (hmem.mono fun z hzQ => half_holder_dist hg hzQ hx)
  refine MemLp.of_bound (hcont.aestronglyMeasurable hQ.isOpen.measurableSet)
    (H * ((d : ℝ) * (r / 2)) ^ (1 / 2 : ℝ) + ‖g y‖) ?_
  filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
  have hrel := half_holder_dist hg hx hy
  rw [dist_eq_norm] at hrel
  have hdist : dist x y ≤ r / 2 := by
    change x ∈ openCube y r at hx
    rw [openCube_eq_supBall y hr] at hx
    exact (Metric.mem_ball.mp hx).le
  have hcomp : euclideanDist x y ≤ (d : ℝ) * (r / 2) := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at hdist) (Nat.cast_nonneg _))
  exact (norm_le_norm_sub_add (g x) (g y)).trans (add_le_add
    (hrel.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hcomp (by norm_num)) ENNReal.toReal_nonneg)) le_rfl)

/-- Proposition B.3. The common finite-field grid bound passes to an
arbitrary Sobolev trace and to the limit of the recentered coefficients. -/
theorem holdercut_cutoff (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (nu s α : ℝ), 0 < nu → 0 < s →
    α ∈ Ioo 0 1 → ∀ (X : ℕ) (K : ℝ), 1 ≤ K →
    ∀ (b : ℤ → CoeffField d) (bInf : CoeffField d) (c : ℤ → Mat d),
    (∀ L : Option ℤ, ∀ i j, Measurable ((openCube y (3 ^ m)).indicator (fun x => (L.elim bInf b) x i j))) →
    (∀ L : Option ℤ, ∀ x ∈ openCube y (3 ^ m),
      matTranspose ((L.elim bInf b) x) = -(L.elim bInf b) x) →
    (∀ L : Option ℤ, ∃ M : ℝ, ∀ x ∈ openCube y (3 ^ m),
      ‖HilbertVec.applyMat ((L.elim bInf b) x)‖ ≤ M) →
    (∀ l, matTranspose (c l) = -c l) →
    Tendsto (fun l : ℤ => eLpNormEssSup (fun x =>
      HilbertVec.applyMat (b l x - c l - bInf x)) (volume.restrict (openCube y (3 ^ m))))
        atTop (𝓝 0) →
    (∀ l : ℤ, m ≤ l → HoldercutGridBound m y nu s α X K (b l)) →
    ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞ →
    ∀ u : H1Function (openCube y (3 ^ m)),
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x)
      (openCube y (3 ^ m)) u g →
    ∀ V : Set (Vec d), (V = openCube y (3 ^ (m - 1)) ∨
      (V = closure (openCube y (3 ^ m)) ∧ ∃ w : H10Function (openCube y (3 ^ m)),
        u = w.toH1Function)) →
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u.toFun ∧
      ContinuousOn v V ∧
      (V = closure (openCube y (3 ^ m)) →
        ∀ x ∈ closure (openCube y (3 ^ m)) \ openCube y (3 ^ m), v x = 0) ∧
      ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ α := by
  obtain ⟨C, hC, hfinite⟩ := holdercut_finite d
  refine ⟨C, hC, ?_⟩
  intro m y nu s α hnu hs hα X K hK b bInf c hMeas hSkew hBound hc hlim hgrid
    L hL g hg u hu V hV
  let Q := openCube y (3 ^ m)
  have hgL2 : MemVectorL2 Q g := half_holder_memVectorL2 (by positivity) hg
  obtain ⟨l, h, v, hl, _, hsm, hz, ht, hw, hval, _⟩ :=
    holdercut_approximation m y hnu b bInf c hMeas hSkew hBound hc hlim L hL g hgL2 u hu
  have hV' (i : ℕ) : V = openCube y (3 ^ (m - 1)) ∨
      (V = closure Q ∧ (h i).toFun = 0) :=
    hV.imp_right fun hclose => ⟨hclose.1, hz i hclose.2⟩
  obtain ⟨f, hf, hcont, hbound⟩ := holdercut_limit (hV.imp_right And.left) hval hα.1 X g
    (fun i => by
      obtain ⟨f, hf, _, hh⟩ := hfinite m y nu s α hnu hs hα X K hK (b (l i))
        (hgrid (l i) (hl i)) g hg (h i) (v i) (hsm i) (ht i) (hw i) V (hV' i)
      exact ⟨f, hf, hh⟩)
  refine ⟨f, hf, hcont, ?_, hbound⟩
  intro hVe
  rcases hV with hInner | ⟨_, w, hw⟩
  · have hdiam : (3 : ℝ) ^ (m - 1) < (3 : ℝ) ^ m :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hneq : openCube y (3 ^ (m - 1)) ≠ closure Q := by
      let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      let z : Vec d := fun j => y j + (3 : ℝ) ^ m / 2
      have hz : z ∈ closure Q := by
        rw [show Q = openCube y (3 ^ m) from rfl,
          closure_openCube_eq_supClosedBall y (by positivity), Metric.mem_closedBall,
          dist_pi_le_iff (by positivity)]
        intro j
        simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ m / 2), le_refl]
      intro he
      have hin : z ∈ openCube y (3 ^ (m - 1)) := by rwa [he]
      have hz' := (hin i (mem_univ i)).2
      change y i + (3 : ℝ) ^ m / 2 < y i + (3 : ℝ) ^ (m - 1) / 2 at hz'
      linarith only [hz', hdiam]
    exact (hneq (hInner.symm.trans hVe)).elim
  · subst V
    subst u
    exact holdercut_zero_boundary w hcont hf

end SpontaneousStochasticity.Holdercut
