module

public import IntermittentField.Exponents.Projections.Face
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.HomogDet.Transport
import IntermittentField.Exponents.Oscillation.Sum.Bridge
import IntermittentField.Exponents.Projections.Sobolev
import IntermittentField.Exponents.Replacement.Test
import IntermittentField.Inviscid.Cells.Face
import AnomalousScaling.Exports.HarmonicP3
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Lemma 11.1 for Sobolev functions on a translated cube

`sections/08-exponents.tex:41-60`. The face gradient of a continuous representative of an `H¹`
function is the mean of its weak gradient, and the `j₀ = 0` case of the projection inequality holds
for every `H¹` function, with `P_j∇w` given by the means of the weak gradient.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open scoped ENNReal Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- **`H¹` face agreement.** If the continuous function `f` represents `w ∈ H¹(c + □_n)`, then
`|Q|⁻¹ ∫_{∂Q} f n_Q` is the mean of `∇w` over `Q`. -/
theorem exlocal_faceGrad_eq (c : Vec d) (n : ℤ) (w : H1Function (cube c n)) {f : Vec d → ℝ}
    (hf : Continuous f) (hfw : w.toFun =ᵐ[volume.restrict (cube c n)] f) :
    cubeFaceGrad c n f = volumeAverageVec (cube c n) w.grad := by
  funext i
  set L : ℝ := (3 : ℝ) ^ n with hL
  have hL0 : 0 < L := zpow_pos (by norm_num) _
  have hU : IsOpenBoundedConvexDomain (cube c n) := by
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) c n
  have hbox : cube c n = Set.pi univ fun j ↦ Ioo (c j - L / 2) (c j + L / 2) :=
    TwoLevel.chain_cube_eq_pi c n
  -- the concentric boxes of relative side `t k`
  set t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2) with ht
  set Q : ℝ → Set (Vec d) := fun s ↦
    Set.pi univ fun j ↦ Ioo (c j - s * L / 2) (c j + s * L / 2) with hQ
  have ht0 : ∀ k, 0 < t k ∧ t k < 1 := fun k ↦ by
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by simp
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    have h0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    constructor <;> simp only [ht] <;> linarith
  have hQm : ∀ s, MeasurableSet (Q s) := fun s ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQsub : ∀ s, s ≤ 1 → Q s ⊆ cube c n := fun s hs x hx ↦ by
    rw [hbox]
    intro j _
    have := mul_le_mul_of_nonneg_right hs hL0.le
    exact ⟨by linarith only [(hx j trivial).1, this], by linarith only [(hx j trivial).2, this]⟩
  have key : ∀ k, t k * L * ∫ x in Q (t k), w.grad x i =
      ∫ x in Q (t k), (f (Function.update x i (c i + t k * L / 2)) -
        f (Function.update x i (c i - t k * L / 2))) := by
    intro k
    obtain ⟨ht1, ht2⟩ := ht0 k
    set s : ℝ := (t k + 1) / 2 with hs
    have hts : t k < s := by rw [hs]; linarith
    have hs1 : s < 1 := by rw [hs]; linarith
    have hsL : t k * L < s * L := mul_lt_mul_of_pos_right hts hL0
    have hsL1 : s * L < L := mul_lt_of_lt_one_left hL0 hs1
    set K : Set (Vec d) := Set.pi univ fun j ↦ Icc (c j - t k * L / 2) (c j + t k * L / 2) with hK
    have hKs : K ⊆ Q s := fun x hx j _ ↦
      ⟨by linarith only [(hx j trivial).1, hsL], by linarith only [(hx j trivial).2, hsL]⟩
    obtain ⟨φ, hφ, -, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (s := Q s) (t := K) (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
      (isClosed_set_pi fun _ _ ↦ isClosed_Icc) hKs
    have htsupp : tsupport φ ⊆ Set.pi univ fun j ↦ Icc (c j - s * L / 2) (c j + s * L / 2) := by
      rw [tsupport, hsupp]
      exact closure_minimal (Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
        (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
    have hsubU : tsupport φ ⊆ cube c n := fun x hx ↦ by
      rw [hbox]
      intro j _
      exact ⟨by linarith only [(htsupp hx j trivial).1, hsL1],
        by linarith only [(htsupp hx j trivial).2, hsL1]⟩
    have hcpt : HasCompactSupport φ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) htsupp
    obtain ⟨v, hv⟩ := memH10_mul_of_contDiff_hasCompactSupport hU hφ hcpt hsubU ⟨w, rfl⟩
    have hv' : v.toH1Function.toFun = fun x ↦ φ x * w.toFun x := hv
    have hface := ivcells_face hU.isOpen hU.isBoundedDomain.isBounded v (w := fun x ↦ φ x * f x)
      (hφ.continuous.mul hf) (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsubU h), zero_mul])
      (by
        filter_upwards [hfw] with x hx
        rw [hv', ← hx])
      (a := fun j ↦ c j - t k * L / 2) (b := fun j ↦ c j + t k * L / 2)
      (fun j ↦ by have := mul_pos ht1 hL0; linarith) (hQsub _ ht2.le) i
    change (c i + t k * L / 2 - (c i - t k * L / 2)) * ∫ x in Q (t k), v.toH1Function.grad x i =
      ∫ x in Q (t k), (φ (Function.update x i (c i + t k * L / 2)) *
          f (Function.update x i (c i + t k * L / 2)) -
        φ (Function.update x i (c i - t k * L / 2)) *
          f (Function.update x i (c i - t k * L / 2))) at hface
    have hopen : IsOpen (Q (t k)) := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
    have hQK : Q (t k) ⊆ K := Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self
    -- `∇v = ∇w` on the box, where `φ = 1`
    have hgrad : ∀ᵐ x ∂volume.restrict (Q (t k)), v.toH1Function.grad x i = w.grad x i := by
      set w' := w.restrict hopen (hQsub _ ht2.le)
      set v' := v.toH1Function.restrict hopen (hQsub _ ht2.le)
      have heq : Set.EqOn v'.toFun w'.toFun (Q (t k)) := fun x hx ↦ by
        change v.toH1Function.toFun x = w.toFun x
        rw [hv']
        simp only [(h1 x).1 (hQK hx), one_mul]
      have hv'' : HasWeakPartialDerivOn (Q (t k)) i w'.toFun fun x ↦ v'.grad x i := by
        intro ψ hψ hψc hψs
        rw [← v'.hasWeakGradient i ψ hψ hψc hψs]
        exact setIntegral_congr_fun (hQm _) fun x hx ↦ by simp only [heq hx]
      exact HasWeakPartialDerivOn.ae_eq hopen (exrepl_gradLocInt v' i) (exrepl_gradLocInt w' i)
        hv'' (w'.hasWeakGradient i)
    have hone : ∀ x ∈ Q (t k), ∀ z : ℝ, z ∈ Icc (c i - t k * L / 2) (c i + t k * L / 2) →
        φ (Function.update x i z) = 1 := fun x hx z hz ↦ by
      refine (h1 _).1 fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hQK hx j trivial
    have hle : c i - t k * L / 2 ≤ c i + t k * L / 2 := by
      have := mul_pos ht1 hL0
      linarith
    rw [integral_congr_ae hgrad, show c i + t k * L / 2 - (c i - t k * L / 2) = t k * L by ring]
      at hface
    refine hface.trans (setIntegral_congr_fun (hQm _) fun x hx ↦ ?_)
    simp only [hone x hx _ (right_mem_Icc.2 hle), hone x hx _ (left_mem_Icc.2 hle), one_mul]
  -- the limit `t → 1`
  have htlim : Tendsto t atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k ↦ ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [sub_zero] using h.const_sub 1
  have hmem : ∀ x ∈ cube c n, ∀ᶠ k in atTop, x ∈ Q (t k) := by
    intro x hx
    rw [hbox] at hx
    have : ∀ j, ∀ᶠ k in atTop, x j ∈ Ioo (c j - t k * L / 2) (c j + t k * L / 2) := fun j ↦ by
      have hlo : Tendsto (fun k ↦ c j - t k * L / 2) atTop (𝓝 (c j - 1 * L / 2)) :=
        ((htlim.mul_const L).div_const 2).const_sub _
      have hhi : Tendsto (fun k ↦ c j + t k * L / 2) atTop (𝓝 (c j + 1 * L / 2)) :=
        ((htlim.mul_const L).div_const 2).const_add _
      rw [one_mul] at hlo hhi
      exact (hlo.eventually_lt_const (hx j trivial).1).and
        (hhi.eventually_const_lt (hx j trivial).2)
    exact (eventually_all.2 this).mono fun k hk j _ ↦ hk j
  have hfin : IsFiniteMeasure (volume.restrict (cube c n)) :=
    isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  have hdct : ∀ (g : ℕ → Vec d → ℝ) (g₀ bound : Vec d → ℝ),
      (∀ k, AEStronglyMeasurable (g k) (volume.restrict (cube c n))) →
      Integrable bound (volume.restrict (cube c n)) →
      (∀ k, ∀ x ∈ Q (t k), ‖g k x‖ ≤ bound x) → (∀ x, 0 ≤ bound x) →
      (∀ x ∈ cube c n, Tendsto (fun k ↦ g k x) atTop (𝓝 (g₀ x))) →
      Tendsto (fun k ↦ ∫ x in Q (t k), g k x) atTop (𝓝 (∫ x in cube c n, g₀ x)) := by
    intro g g₀ bound hg hb hbd hb0 hlim
    have hr : ∀ k, ∫ x in Q (t k), g k x = ∫ x in cube c n, (Q (t k)).indicator (g k) x :=
      fun k ↦ by rw [setIntegral_indicator (hQm _), Set.inter_eq_right.2 (hQsub _ (ht0 k).2.le)]
    simp only [hr]
    refine tendsto_integral_of_dominated_convergence bound (fun k ↦ (hg k).indicator (hQm _)) hb
      (fun k ↦ .of_forall fun x ↦ ?_) ?_
    · by_cases hx : x ∈ Q (t k)
      · rw [indicator_of_mem hx]; exact hbd k x hx
      · rw [indicator_of_notMem hx, norm_zero]; exact hb0 x
    · filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
      refine (hlim x hx).congr' ?_
      filter_upwards [hmem x hx] with k hk using (indicator_of_mem hk _).symm
  have hgi : Integrable (fun x ↦ w.grad x i) (volume.restrict (cube c n)) :=
    (w.gradMemL2 i).integrable (by norm_num)
  have hA : Tendsto (fun k ↦ t k * L * ∫ x in Q (t k), w.grad x i) atTop
      (𝓝 (1 * L * ∫ x in cube c n, w.grad x i)) :=
    (htlim.mul_const L).mul (hdct (fun _ x ↦ w.grad x i) _ (fun x ↦ ‖w.grad x i‖)
      (fun _ ↦ hgi.1) hgi.norm (fun _ _ _ ↦ le_rfl) (fun _ ↦ norm_nonneg _)
      fun _ _ ↦ tendsto_const_nhds)
  have hcont : ∀ z : ℝ, Continuous fun x : Vec d ↦ f (Function.update x i z) := fun z ↦
    hf.comp (continuous_id.update i continuous_const)
  obtain ⟨B, hB⟩ := (isCompact_univ_pi fun j : Fin d ↦
    isCompact_Icc (a := c j - L / 2) (b := c j + L / 2)).exists_bound_of_continuousOn hf.continuousOn
  have hBd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x ∈ cube c n, ∀ z : ℝ, z = c i + s * L / 2 ∨
      z = c i - s * L / 2 → ‖f (Function.update x i z)‖ ≤ B := by
    intro s hs0 hs1 x hx z hz
    refine hB _ fun j _ ↦ ?_
    rw [hbox] at hx
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      have h1 := mul_le_mul_of_nonneg_right hs1 hL0.le
      have h0 := mul_nonneg hs0 hL0.le
      rcases hz with rfl | rfl <;> constructor <;> linarith
    · rw [Function.update_of_ne hj]
      exact Ioo_subset_Icc_self (hx j trivial)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB c fun j _ ↦ ⟨by linarith, by linarith⟩)
  have hR := hdct (fun k x ↦ f (Function.update x i (c i + t k * L / 2)) -
      f (Function.update x i (c i - t k * L / 2)))
    (fun x ↦ f (Function.update x i (c i + L / 2)) - f (Function.update x i (c i - L / 2)))
    (fun _ ↦ B + B) (fun k ↦ ((hcont _).sub (hcont _)).aestronglyMeasurable) (integrable_const _)
    (fun k x hx ↦ (norm_sub_le _ _).trans (add_le_add
      (hBd _ (ht0 k).1.le (ht0 k).2.le x (hQsub _ (ht0 k).2.le hx) _ (.inl rfl))
      (hBd _ (ht0 k).1.le (ht0 k).2.le x (hQsub _ (ht0 k).2.le hx) _ (.inr rfl))))
    (fun _ ↦ add_nonneg hB0 hB0) fun x _ ↦ by
      have hhi : Tendsto (fun k ↦ c i + t k * L / 2) atTop (𝓝 (c i + L / 2)) := by
        simpa only [one_mul] using ((htlim.mul_const L).div_const 2).const_add (c i)
      have hlo : Tendsto (fun k ↦ c i - t k * L / 2) atTop (𝓝 (c i - L / 2)) := by
        simpa only [one_mul] using ((htlim.mul_const L).div_const 2).const_sub (c i)
      have hu : Continuous fun z : ℝ ↦ f (Function.update x i z) :=
        hf.comp (continuous_const.update i continuous_id)
      exact ((hu.tendsto _).comp hhi).sub ((hu.tendsto _).comp hlo)
  have hlim := tendsto_nhds_unique (hA.congr key) hR
  rw [one_mul] at hlim
  have hint : ∀ z : ℝ, Integrable (fun x ↦ f (Function.update x i z))
      (volume.restrict (cube c n)) := fun z ↦ integrableOn_cube (hcont z)
  rw [integral_sub (hint _) (hint _)] at hlim
  simp only [cubeFaceGrad, cubeFaceAvg, volumeAverageVec, volumeAverage, ← hL]
  rw [← mul_sub, ← hlim]
  field_simp

/-- **Lemma 11.1 for `H¹` functions** with `j₀ = 0` (`e.ex.proj`): the normalized oscillation
`M(x + □_i; w)` is bounded by the weighted sum of the `ℓ²` averages of the means of `∇w` over the
cubes of relative side `3^{-j}`. -/
theorem exlocal_poincare_h1 (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (w : H1Function (cube x i)),
      ENNReal.ofReal (cubeOscillation (cube x i) i w.toFun) ≤
        ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(j : ℝ)) *
          √(descendantsAverage (originCube d i) j fun R ↦
            vecNormSq (volumeAverageVec (cube (x + latticePt R.scale R.index) R.scale) w.grad))) := by
  obtain ⟨C, hC, H⟩ := exproj_poincare_h1 d
  refine ⟨C, hC, fun x i w ↦ ?_⟩
  set Q := originCube d i with hQ
  have hsub : rotCube (1 : Mat d) x i ⊆ cube x i := (compare_rotCube_one x i).subset
  have hopen : IsOpen (rotCube (1 : Mat d) x i) :=
    (isOpenBoundedConvexDomain_rotCube (one_mem _) x i).isOpen
  have h := H x i (w.restrict hopen hsub) 0
  dsimp only at h
  set u := H1Function.rigidPull (R := 1) (one_mem _) x i (w.restrict hopen hsub) with hu
  have hfun : u.toFun = fun y ↦ w.toFun (x + y) := by
    funext y
    rw [hu, H1Function.rigidPull_toFun, add_comm x y]
    exact congrArg w.toFun (Matrix.one_mulVec _)
  have hgrad : u.grad = fun y ↦ w.grad (x + y) := by
    funext y
    rw [hu, H1Function.rigidPull_grad, add_comm x y]
    change Matrix.mulVec (Matrix.transpose 1) (w.grad (Matrix.mulVec 1 (y + x))) = w.grad (y + x)
    rw [Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec]
  have hQ0 : latticePt Q.scale Q.index = 0 := by ext a; simp [latticePt, Q, originCube]
  have hcz : ∀ (z : Vec d) (l : ℤ), cube (x + z) l = x +ᵥ cube z l := fun z l ↦ by
    simp only [cube, add_vadd]
  have hosc : cubeOscillation (cube x i) i w.toFun =
      (3 : ℝ) ^ (-i) * (cubeBesovDepthAverage Q 2 u.toFun 0) ^ (1 / 2 : ℝ) := by
    rw [hfun]
    exact exosc_cubeOscillation_eq_of_memLp i x (hfun ▸ u.memL2_normalizedCubeMeasure)
  have hterm : ∀ j : ℕ, cubeBesovNegativeVectorDepthSeminorm Q 1 u.grad (0 + j) =
      (3 : ℝ) ^ (-(j : ℝ)) * √(descendantsAverage Q j fun R ↦
        vecNormSq (volumeAverageVec (cube (x + latticePt R.scale R.index) R.scale) w.grad)) := by
    intro j
    rw [zero_add, cubeBesovNegativeVectorDepthSeminorm, neg_one_mul,
      cubeBesovNegativeVectorDepthAverage]
    congr 3
    funext R
    congr 1
    funext a
    rw [cubeAverageVec, cubeAverage_eq_volumeAverage_cube, hcz, volumeAverageVec, volumeAverage_vadd,
      hgrad]
  simp only [← hQ, hterm] at h
  have hs : cubeScaleFactor Q = (3 : ℝ) ^ i := rfl
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-i) := zpow_nonneg (by norm_num) _
  rw [hosc, ENNReal.ofReal_mul h3]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul h3, hs, zpow_neg, mul_left_comm,
    inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), mul_one]

end IntermittentField
