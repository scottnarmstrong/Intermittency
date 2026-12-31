module

public import MatrixChaos.Composition.Forward.Limit
import MatrixChaos.Composition.Moments.Jacobian
import MatrixChaos.Common.FieldLaw.Freezing
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Time increments of forward Euler compositions and their derivatives

The left-hand composition supplies a past-measurable location and derivative.
Freezing the right-hand composition at that location gives the small-time
bounds before passing to any Euler limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
theorem forward_lintegral_enorm_pow_le {G : Type*} [NormedAddCommGroup G]
    {f : Ω → G} {q : ℕ} {C : ℝ} (hf : Integrable (fun ω => ‖f ω‖ ^ q) P)
    (hC : ∫ ω, ‖f ω‖ ^ q ∂P ≤ C) :
    ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal C := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hC)
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun ω => ‖f ω‖ ^ q) hf (.of_forall fun _ => by positivity)]
  exact (lintegral_congr fun ω => by rw [ENNReal.ofReal_pow (norm_nonneg (f ω)), ofReal_norm]).le

private theorem forward_freeze_weighted {G : Type*} [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] {𝒢 ℋ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (hℋ : ℋ ≤ mΩ) (hind : Indep ℋ 𝒢 P)
    {Y : Ω → E d} (hY : Measurable[𝒢] Y) {H : Ω → ℝ≥0∞} (hH : Measurable[𝒢] H)
    {F : Ω → E d → G} (hF : @Measurable (Ω × E d) G (.prod ℋ inferInstance) _
      (Function.uncurry F)) (q : ℕ) (D : E d → ℝ≥0∞)
    (hD : ∀ y, ∫⁻ ω, ‖F ω y‖ₑ ^ q ∂P ≤ D y) :
    ∫⁻ ω, H ω * ‖F ω (Y ω)‖ₑ ^ q ∂P ≤ ∫⁻ ω, H ω * D (Y ω) ∂P := by
  have hid : @Measurable Ω Ω mΩ ℋ id := measurable_id'' hℋ
  have hi : Indep (MeasurableSpace.comap id ℋ) 𝒢 P := by simpa only [MeasurableSpace.comap_id] using hind
  have hm : @Measurable ((E d × ℝ≥0∞) × Ω) ℝ≥0∞ (.prod inferInstance ℋ) _
      (fun p => p.1.2 * ‖F p.2 p.1.1‖ₑ ^ q) :=
    (measurable_snd.comp measurable_fst).mul
      ((hF.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).enorm.pow_const q)
  have he := lintegral_comp_indep_eq h𝒢 (hY.prodMk hH) hid hi hm
  dsimp only [id] at he
  rw [he]
  refine lintegral_mono fun ω => ?_
  have hm' : @Measurable Ω G mΩ _ (fun ω' => F ω' (Y ω)) :=
    hF.comp ((measurable_id'' hℋ).prodMk measurable_const)
  have hm'' : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω' => ‖F ω' (Y ω)‖ₑ ^ q) := by
    let : MeasurableSpace Ω := mΩ
    exact hm'.enorm.pow_const q
  rw [@lintegral_const_mul Ω mΩ P (H ω) _ hm'']
  exact mul_le_mul_of_nonneg_left (hD (Y ω)) (by positivity)

omit [IsProbabilityMeasure P] in
theorem forward_lintegral_add_pow_le {G : Type*} [NormedAddCommGroup G]
    {f g : Ω → G} (hf : AEMeasurable (fun ω => ‖f ω‖ₑ) P)
    (hg : AEMeasurable (fun ω => ‖g ω‖ₑ) P) {q : ℕ} (hq : 1 ≤ q) :
    ∫⁻ ω, ‖f ω + g ω‖ₑ ^ q ∂P ≤
      (2 : ℝ≥0∞) ^ (q - 1) * ((∫⁻ ω, ‖f ω‖ₑ ^ q ∂P) + (∫⁻ ω, ‖g ω‖ₑ ^ q ∂P)) := by
  rw [← lintegral_add_left' (hf.pow_const q), ← lintegral_const_mul''
    (f := fun ω => ‖f ω‖ₑ ^ q + ‖g ω‖ₑ ^ q) _ ((hf.pow_const q).add (hg.pow_const q))]
  refine lintegral_mono fun ω => (pow_le_pow_left' (enorm_add_le _ _) _).trans ?_
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (‖f ω‖ₑ) (‖g ω‖ₑ)
    (p := (q : ℝ)) (by exact_mod_cast hq)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hq] at h
  simpa only [ENNReal.rpow_natCast] using h

/-- Both one-endpoint comparisons can use the same constant. The same estimate
also gives the spatial increment on one partition and a bound on the derivative. -/
theorem exists_forwardEuler_moment_bounds (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (Λ : ℝ≥0) (B : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ {b : ℝ≥0 → ℝ≥0 → ℝ},
      (∀ a a', a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) →
      ∀ {r s t : ℝ≥0}, r ≤ s → s ≤ t → t ≤ Λ →
      ∀ {π ρ : List ℝ≥0}, IsFlowPartition r s π → IsFlowPartition s t ρ →
      let V := fun u ω y => -W u ω y
      let F := flowEuler V b (π ++ ρ.tail)
      let L := flowEuler V b π
      let R := flowEuler V b ρ
      ∀ x y : EuclideanSpace ℝ (Fin d),
      ((∫⁻ ω, ‖F ω x - L ω x‖ₑ ^ q ∂P) +
        (∫⁻ ω, ‖fderiv ℝ (F ω) x - fderiv ℝ (L ω) x‖ₑ ^ q ∂P) ≤
          C * (edist t s) ^ ((q : ℝ) / 2)) ∧
      ((∫⁻ ω, ‖F ω x - R ω x‖ₑ ^ q ∂P) +
        (∫⁻ ω, ‖fderiv ℝ (F ω) x - fderiv ℝ (R ω) x‖ₑ ^ q ∂P) ≤
          C * (edist s r) ^ ((q : ℝ) / 2)) ∧
      ((∫⁻ ω, ‖R ω x - R ω y‖ₑ ^ q ∂P) +
        (∫⁻ ω, ‖fderiv ℝ (R ω) x - fderiv ℝ (R ω) y‖ₑ ^ q ∂P) ≤ C * edist x y ^ q) ∧
      (∫⁻ ω, ‖fderiv ℝ (R ω) x‖ₑ ^ q ∂P) ≤ C := by
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let h := hW.isFlowDriver_forward hd hQ 0 Λ
  obtain ⟨Cs, hs⟩ := h.exists_moment_flowEuler_sub_self_le B hq
  obtain ⟨Cj, hj⟩ := h.exists_moment_fderiv_flowEuler_sub_one_le B hq
  obtain ⟨Cj₀, hj₀⟩ := h.exists_moment_fderiv_flowEuler_le B hq
  obtain ⟨Cx, hx⟩ := h.exists_moment_flowEuler_sub_le B hq
  obtain ⟨Cjx, hjx⟩ := h.exists_moment_fderiv_flowEuler_sub_le B hq
  let K : ℝ≥0 := max Cs.toNNReal (max Cj.toNNReal (max Cj₀.toNNReal (max Cx.toNNReal Cjx.toNNReal)))
  let N : ℝ≥0 := 2 ^ (q - 1)
  have hK (z : ℝ) (hz : z = Cs ∨ z = Cj ∨ z = Cj₀ ∨ z = Cx ∨ z = Cjx) :
      ENNReal.ofReal z ≤ (K : ℝ≥0∞) := by
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      simp [K, le_max_iff]
  refine ⟨(1 + N) * (K + K * K + K * K) + (K + K), ?_⟩
  intro b hb r s t hrs hst ht π ρ hπ hρ V' F L R x y
  have hsΛ := hst.trans ht
  have hb' (a a' : ℝ≥0) (_ : 0 ≤ a) (ha : a ≤ a') (ha' : a' ≤ Λ) := hb a a' ha ha'
  have hmem {a c : ℝ≥0} {ν : List ℝ≥0} (hν : IsFlowPartition a c ν) (hc : c ≤ Λ)
      (u : ℝ≥0) (hu : u ∈ ν) : u ∈ Icc 0 Λ := ⟨zero_le, (hν.mem_Icc hu).2.trans hc⟩
  have hsM {a c : ℝ≥0} {ν : List ℝ≥0} (hν : IsFlowPartition a c ν) (hc : c ≤ Λ) (z : E d) :
      (∫⁻ ω, ‖flowEuler V b ν ω z - z‖ₑ ^ q ∂P) ≤ (K : ℝ≥0∞) * edist c a ^ ((q : ℝ) / 2) := by
    have H := hs b hb' ν hν.2.2 a c zero_le hc (fun _ => hν.mem_Icc) z
    refine (forward_lintegral_enorm_pow_le H.1 H.2).trans ?_
    have hac := (hν.mem_Icc (List.mem_of_head? hν.1)).2
    rw [ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      edist_dist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hac)), NNReal.coe_sub hac]
    gcongr
    exact hK _ (Or.inl rfl)
  have hjM {a c : ℝ≥0} {ν : List ℝ≥0} (hν : IsFlowPartition a c ν) (hc : c ≤ Λ) (z : E d) :
      (∫⁻ ω, ‖fderiv ℝ (flowEuler V b ν ω) z - 1‖ₑ ^ q ∂P) ≤
        (K : ℝ≥0∞) * edist c a ^ ((q : ℝ) / 2) := by
    have H := hj b hb' ν hν.2.2 a c zero_le hc (fun _ => hν.mem_Icc) z
    refine (forward_lintegral_enorm_pow_le H.1 H.2).trans ?_
    have hac := (hν.mem_Icc (List.mem_of_head? hν.1)).2
    rw [ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      edist_dist, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hac)), NNReal.coe_sub hac]
    gcongr
    exact hK _ (Or.inr (Or.inl rfl))
  have hjU {a c : ℝ≥0} {ν : List ℝ≥0} (hν : IsFlowPartition a c ν) (hc : c ≤ Λ) (z : E d) :
      (∫⁻ ω, ‖fderiv ℝ (flowEuler V b ν ω) z‖ₑ ^ q ∂P) ≤ (K : ℝ≥0∞) := by
    have H := hj₀ b hb' ν hν.2.2 (hmem hν hc) z
    exact (forward_lintegral_enorm_pow_le H.1 H.2).trans (hK _ (Or.inr (Or.inr (Or.inl rfl))))
  have hxR (z w : E d) : (∫⁻ ω, ‖R ω z - R ω w‖ₑ ^ q ∂P) ≤ (K : ℝ≥0∞) * edist z w ^ q := by
    have H := hx b hb' ρ hρ.2.2 (hmem hρ ht) z w
    refine (forward_lintegral_enorm_pow_le H.1 H.2).trans ?_
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (norm_nonneg _), edist_eq_enorm_sub, ofReal_norm]
    gcongr
    exact hK _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hjR (z w : E d) : (∫⁻ ω, ‖fderiv ℝ (R ω) z - fderiv ℝ (R ω) w‖ₑ ^ q ∂P) ≤
      (K : ℝ≥0∞) * edist z w ^ q := by
    have H := hjx b hb' ρ hρ.2.2 (hmem hρ ht) z w
    refine (forward_lintegral_enorm_pow_le H.1 H.2).trans ?_
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (norm_nonneg _), edist_eq_enorm_sub, ofReal_norm]
    gcongr
    exact hK _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  let Y (ω : Ω) := L ω x
  let U (ω : Ω) := fderiv ℝ (L ω) x
  let J (ω : Ω) (z : E d) := fderiv ℝ (R ω) z
  let hL := hW.isFlowDriver_forward hd hQ r Λ
  let hR := hW.isFlowDriver_forward hd hQ s Λ
  have hy : Measurable[compSigma P W r s] Y :=
    (hL.measurable_flowEuler_band hsΛ (fun _ => hπ.mem_Icc)).comp
      (measurable_id.prodMk measurable_const)
  have hu : Measurable[compSigma P W r s] U :=
    (hL.measurable_fderiv_flowEuler_band hsΛ (fun _ => hπ.mem_Icc)).comp
      (measurable_id.prodMk measurable_const)
  have hr : @Measurable (Ω × E d) (E d) (.prod (compSigma P W s t) inferInstance) _
      (Function.uncurry R) := hR.measurable_flowEuler_band ht (fun _ => hρ.mem_Icc)
  have hjm : @Measurable (Ω × E d) (E d →L[ℝ] E d) (.prod (compSigma P W s t) inferInstance) _
      (Function.uncurry J) := hR.measurable_fderiv_flowEuler_band ht (fun _ => hρ.mem_Icc)
  have freeze {G : Type} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
      {H : Ω → ℝ≥0∞} (hH : Measurable[compSigma P W r s] H)
      {A : Ω → E d → G} (hA : @Measurable (Ω × E d) G (.prod (compSigma P W s t) inferInstance) _
        (Function.uncurry A)) (D : E d → ℝ≥0∞)
      (hD : ∀ z, ∫⁻ ω, ‖A ω z‖ₑ ^ q ∂P ≤ D z) :=
    forward_freeze_weighted (hL.le s) (hR.le t) (hW.indep_compSigma_bands r s t) hy hH hA q D hD
  have hF (ω : Ω) : F ω = R ω ∘ L ω := flowEuler_append hπ.2.1 hρ.1 ω
  have hJ (ω : Ω) : fderiv ℝ (F ω) x = J ω (Y ω) * U ω := by
    rw [hF, fderiv_comp x (differentiable_flowEuler (fun u ω => (h.smooth u ω).differentiable
      (by norm_num)) ρ ω (Y ω)) (differentiable_flowEuler (fun u ω => (h.smooth u ω).differentiable
      (by norm_num)) π ω x)]
    rfl
  have hOne : Measurable[compSigma P W r s] (fun _ : Ω => (1 : ℝ≥0∞)) := measurable_const
  have hright := freeze (A := fun ω z => R ω z - z) hOne
    (hr.sub measurable_snd) (fun _ => (K : ℝ≥0∞) * edist t s ^ ((q : ℝ) / 2)) (hsM hρ ht)
  have hleft := freeze (A := fun ω z => R ω z - R ω x) hOne
    (hr.sub (hr.comp (measurable_fst.prodMk measurable_const) :
      @Measurable (Ω × E d) (E d) (.prod (compSigma P W s t) inferInstance) _ (fun p => R p.1 x)))
    (fun z => (K : ℝ≥0∞) * edist z x ^ q) (fun z => hxR z x)
  have huq : Measurable[compSigma P W r s] (fun ω => ‖U ω‖ₑ ^ q) := by
    let : MeasurableSpace Ω := compSigma P W r s
    exact hu.enorm.pow_const q
  have hudq : Measurable[compSigma P W r s] (fun ω => ‖U ω - 1‖ₑ ^ q) := by
    let : MeasurableSpace Ω := compSigma P W r s
    exact (hu.sub measurable_const).enorm.pow_const q
  have hrightJ := freeze (A := fun ω z => J ω z - 1) huq (hjm.sub measurable_const)
    (fun _ => (K : ℝ≥0∞) * edist t s ^ ((q : ℝ) / 2)) (hjM hρ ht)
  have hleftJ₁ := freeze (A := J) hudq hjm
    (fun _ => (K : ℝ≥0∞)) (hjU hρ ht)
  have hleftJ₂ := freeze (A := fun ω z => J ω z - J ω x) hOne
    (hjm.sub (hjm.comp (measurable_fst.prodMk measurable_const) :
      @Measurable (Ω × E d) (E d →L[ℝ] E d) (.prod (compSigma P W s t) inferInstance) _
        (fun p => J p.1 x))) (fun z => (K : ℝ≥0∞) * edist z x ^ q) (fun z => hjR z x)
  have hYₘ := hy.mono (hL.le s) le_rfl
  have hUₘ := hu.mono (hL.le s) le_rfl
  have hJₘ (Z : Ω → E d) (hZ : Measurable Z) : Measurable (fun ω => J ω (Z ω)) :=
    hjm.comp ((measurable_id'' (hR.le t)).prodMk hZ)
  have hYsub : (∫⁻ ω, edist (Y ω) x ^ q ∂P) ≤ (K : ℝ≥0∞) * edist s r ^ ((q : ℝ) / 2) := by
    simpa only [edist_eq_enorm_sub] using hsM hπ hsΛ x
  have hleft' : (∫⁻ ω, ‖R ω (Y ω) - R ω x‖ₑ ^ q ∂P) ≤
      (K : ℝ≥0∞) * K * edist s r ^ ((q : ℝ) / 2) := by
    simp only [one_mul] at hleft
    rw [lintegral_const_mul _ ((hYₘ.edist measurable_const).pow_const q)] at hleft
    exact hleft.trans ((mul_le_mul_of_nonneg_left hYsub (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  have henorm (S T : E d →L[ℝ] E d) : ‖S * T‖ₑ ≤ ‖S‖ₑ * ‖T‖ₑ := by
    rw [← ofReal_norm (S * T), ← ofReal_norm S, ← ofReal_norm T,
      ← ENNReal.ofReal_mul (norm_nonneg S)]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le S T)
  have hrightJ' : (∫⁻ ω, ‖fderiv ℝ (F ω) x - U ω‖ₑ ^ q ∂P) ≤
      (K : ℝ≥0∞) * K * edist t s ^ ((q : ℝ) / 2) := by
    refine (lintegral_mono fun ω => ?_).trans (hrightJ.trans ?_)
    · rw [hJ, ← sub_one_mul, ← mul_pow]
      exact pow_le_pow_left' ((henorm _ _).trans_eq (mul_comm _ _)) _
    · simp_rw [mul_comm _ ((K : ℝ≥0∞) * _)]
      rw [lintegral_const_mul _ (hUₘ.enorm.pow_const q)]
      exact (mul_le_mul_of_nonneg_left (hjU hπ hsΛ x) (by positivity)).trans_eq (by ac_rfl)
  let A (ω : Ω) := J ω (Y ω) * (U ω - 1)
  let D (ω : Ω) := J ω (Y ω) - J ω x
  have hA : (∫⁻ ω, ‖A ω‖ₑ ^ q ∂P) ≤ (K : ℝ≥0∞) * K * edist s r ^ ((q : ℝ) / 2) := by
    refine (lintegral_mono fun ω => ?_).trans (hleftJ₁.trans ?_)
    · rw [← mul_pow]
      exact pow_le_pow_left' ((henorm _ _).trans_eq (mul_comm _ _)) _
    · simp_rw [mul_comm _ (K : ℝ≥0∞)]
      rw [lintegral_const_mul (f := fun ω => ‖U ω - 1‖ₑ ^ q) _
        ((hUₘ.sub measurable_const).enorm.pow_const q)]
      exact (mul_le_mul_of_nonneg_left (hjM hπ hsΛ x) (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have hD : (∫⁻ ω, ‖D ω‖ₑ ^ q ∂P) ≤ (K : ℝ≥0∞) * K * edist s r ^ ((q : ℝ) / 2) := by
    simp only [one_mul] at hleftJ₂
    rw [lintegral_const_mul _ ((hYₘ.edist measurable_const).pow_const q)] at hleftJ₂
    exact hleftJ₂.trans ((mul_le_mul_of_nonneg_left hYsub (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  have heJ (ω : Ω) : fderiv ℝ (F ω) x - J ω x = A ω + D ω := by
    rw [hJ]
    simp only [A, D, mul_sub, mul_one]
    abel
  have hleftJ' := forward_lintegral_add_pow_le (P := P) (f := A) (g := D)
    ((hJₘ Y hYₘ).mul (hUₘ.sub measurable_const)).enorm.aemeasurable
    ((hJₘ Y hYₘ).sub (hJₘ _ measurable_const)).enorm.aemeasurable (q := q) (by omega)
  change (∫⁻ ω, ‖A ω + D ω‖ₑ ^ q ∂P) ≤ _ at hleftJ'
  have hleftJ'' := hleftJ'.trans (mul_le_mul_of_nonneg_left (add_le_add hA hD) (by positivity))
  rw [← add_mul, ← mul_assoc] at hleftJ''
  let T : ℝ≥0∞ := (K : ℝ≥0∞) + K * K + K * K
  let C : ℝ≥0∞ := (1 + (N : ℝ≥0∞)) * T + ((K : ℝ≥0∞) + K)
  have hTK : (K : ℝ≥0∞) + K * K ≤ T := le_add_of_nonneg_right (by positivity)
  have hT : T ≤ C := by
    calc
      T ≤ (1 + (N : ℝ≥0∞)) * T := le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity))
      _ ≤ C := le_add_of_nonneg_right (by positivity)
  have hTC : (K : ℝ≥0∞) * K + (N : ℝ≥0∞) * ((K : ℝ≥0∞) * K + K * K) ≤ C := by
    have h₁ : (K : ℝ≥0∞) * K ≤ T :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ (K : ℝ≥0∞))).trans hTK
    have h₂ : (K : ℝ≥0∞) * K + K * K ≤ T := by
      dsimp only [T]
      rw [add_assoc]
      exact le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ T + (N : ℝ≥0∞) * T :=
        add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = (1 + (N : ℝ≥0∞)) * T := by rw [add_mul, one_mul]
      _ ≤ C := le_add_of_nonneg_right (by positivity)
  have hK2 : (K : ℝ≥0∞) + K ≤ C := le_add_of_nonneg_left (by positivity)
  have hcoe : (((1 + N) * (K + K * K + K * K) + (K + K) : ℝ≥0) : ℝ≥0∞) = C := by
    push_cast
    rfl
  rw [hcoe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : (∫⁻ ω, ‖F ω x - L ω x‖ₑ ^ q ∂P) ≤ (K : ℝ≥0∞) * edist t s ^ ((q : ℝ) / 2) := by
      simpa only [hF, Function.comp_apply, one_mul, lintegral_const, measure_univ, mul_one] using hright
    refine (add_le_add hpos hrightJ').trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hTK.trans hT) (by positivity)
  · change (∫⁻ ω, ‖F ω x - R ω x‖ₑ ^ q ∂P) +
      (∫⁻ ω, ‖fderiv ℝ (F ω) x - J ω x‖ₑ ^ q ∂P) ≤ _
    simp only [heJ, show ∀ ω, F ω x = R ω (Y ω) from fun ω => congrFun (hF ω) x]
    refine (add_le_add hleft' hleftJ'').trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hTC (by positivity)
  · refine (add_le_add (hxR x y) (hjR x y)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hK2 (by positivity)
  · exact (hjU hρ ht x).trans ((le_add_of_nonneg_right (by positivity)).trans hK2)

end MatrixChaos
