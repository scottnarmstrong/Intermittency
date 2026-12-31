module

public import MatrixChaos.Composition.Forward.TimeMoments
import MatrixChaos.Common.Law.Convergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Joint time-space moment bounds for forward Euler limits -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Jet (d : ℕ) := E d × (E d →L[ℝ] E d)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : ℝ≥0 → ℝ}

private noncomputable def pairMoment (P : Measure Ω) (q : ℕ) (X Y : Ω → Jet d) : ℝ≥0∞ :=
  (∫⁻ ω, ‖(X ω).1 - (Y ω).1‖ₑ ^ q ∂P) + (∫⁻ ω, ‖(X ω).2 - (Y ω).2‖ₑ ^ q ∂P)

omit [IsProbabilityMeasure P] in
private theorem pairMoment_comm {q : ℕ} (X Y : Ω → Jet d) :
    pairMoment P q X Y = pairMoment P q Y X := by
  simp only [pairMoment, enorm_sub_rev]

omit [IsProbabilityMeasure P] in
private theorem pairMoment_triangle {q : ℕ} (hq : 1 ≤ q) {X Y Z : Ω → Jet d}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    pairMoment P q X Z ≤ (2 : ℝ≥0∞) ^ (q - 1) * (pairMoment P q X Y + pairMoment P q Y Z) := by
  have ha := forward_lintegral_add_pow_le (P := P)
    ((hX.fst.sub hY.fst).enorm.aemeasurable) ((hY.fst.sub hZ.fst).enorm.aemeasurable) hq
  have hb := forward_lintegral_add_pow_le (P := P)
    ((hX.snd.sub hY.snd).enorm.aemeasurable) ((hY.snd.sub hZ.snd).enorm.aemeasurable) hq
  simp only [Pi.sub_def, sub_add_sub_cancel] at ha hb
  exact (add_le_add ha hb).trans_eq (by simp only [pairMoment, mul_add]; ac_rfl)

omit [IsProbabilityMeasure P] in
private theorem pairMoment_le_of_tendstoInMeasure {q : ℕ} {X Y : ℕ → Ω → Jet d}
    {X' Y' : Ω → Jet d} {C : ℝ≥0∞} (hX : TendstoInMeasure P X atTop X')
    (hY : TendstoInMeasure P Y atTop Y') (hmX : ∀ n, Measurable (X n)) (hmY : ∀ n, Measurable (Y n))
    (hmX' : Measurable X') (hmY' : Measurable Y') (hC : ∀ n, pairMoment P q (X n) (Y n) ≤ C) :
    pairMoment P q X' Y' ≤ C := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_prodMk hX hY).exists_seq_tendsto_ae
  let f (n : ℕ) (ω : Ω) :=
    ‖(X (ns n) ω).1 - (Y (ns n) ω).1‖ₑ ^ q + ‖(X (ns n) ω).2 - (Y (ns n) ω).2‖ₑ ^ q
  have hf (n : ℕ) : Measurable (f n) :=
    (((hmX _).fst.sub (hmY _).fst).enorm.pow_const q).add
      (((hmX _).snd.sub (hmY _).snd).enorm.pow_const q)
  have he : pairMoment P q X' Y' = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := by
    have hm : Measurable (fun ω => ‖(X' ω).1 - (Y' ω).1‖ₑ ^ q) :=
      (hmX'.fst.sub hmY'.fst).enorm.pow_const q
    rw [pairMoment, ← lintegral_add_left hm]
    refine lintegral_congr_ae (hns.mono fun ω hω => ?_)
    have h₁ := (continuous_fst.tendsto _).comp hω
    have h₂ := (continuous_snd.tendsto _).comp hω
    have h₁' := ((continuous_fst.tendsto _).comp h₁).sub ((continuous_fst.tendsto _).comp h₂)
    have h₂' := ((continuous_snd.tendsto _).comp h₁).sub ((continuous_snd.tendsto _).comp h₂)
    have hpow {G : Type} [NormedAddCommGroup G] {U : ℕ → G} {u : G}
        (hU : Tendsto U atTop (𝓝 u)) :
        Tendsto (fun n => ‖U n‖ₑ ^ q) atTop (𝓝 (‖u‖ₑ ^ q)) :=
      ((ENNReal.continuous_pow q).comp continuous_enorm).tendsto u |>.comp hU
    exact ((hpow h₁').add (hpow h₂')).liminf_eq.symm
  rw [he]
  refine (lintegral_liminf_le hf).trans (liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently)
  have hm : Measurable (fun ω => ‖(X (ns n) ω).1 - (Y (ns n) ω).1‖ₑ ^ q) :=
    ((hmX _).fst.sub (hmY _).fst).enorm.pow_const q
  exact (lintegral_add_left hm _).trans_le (hC (ns n))

theorem forward_bounded_multiplier (hg : Continuous g) (Λ : ℝ≥0) :
    ∃ B : ℝ, ∀ a a' : ℝ≥0, a ≤ a' → a' ≤ Λ → |Real.sqrt (g a)| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := Λ)).exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hg).continuousOn
  exact ⟨B, fun a _ ha hb => hB a ⟨zero_le, ha.trans hb⟩⟩

/-- The spatial derivative and position limits obey the joint moment estimate used
by the two-parameter Kolmogorov theorem. -/
theorem exists_forward_moment_bound (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g)
    {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hm : ∀ s t, s ≤ t → ∀ x, Measurable (fun ω => φ s t ω x) ∧ Measurable (fun ω => J s t ω x))
    (hlim : ∀ s t, s ≤ t → ∀ x (π : ℕ → List ℝ≥0), (∀ n, IsFlowPartition s t (π n)) →
      Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) →
      let F n := flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u)) (π n)
      TendstoInMeasure P (fun n ω => (F n ω x, fderiv ℝ (F n ω) x)) atTop
        (fun ω => (φ s t ω x, J s t ω x)))
    (Λ : ℝ≥0) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C : ℝ≥0, ∀ s t s' t', s ≤ t → s' ≤ t' → t ≤ Λ → t' ≤ Λ →
      ∀ x x' : EuclideanSpace ℝ (Fin d),
      (∫⁻ ω, ‖φ s t ω x - φ s' t' ω x'‖ₑ ^ q ∂P) +
        (∫⁻ ω, ‖J s t ω x - J s' t' ω x'‖ₑ ^ q ∂P) ≤
          C * (edist s s' ^ ((q : ℝ) / 2) + edist t t' ^ ((q : ℝ) / 2) + edist x x' ^ q) := by
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun u _ => Real.sqrt (g u)
  let F (π : List ℝ≥0) (x : E d) (ω : Ω) : Jet d :=
    (flowEuler V b π ω x, fderiv ℝ (flowEuler V b π ω) x)
  let X (s t : ℝ≥0) (x : E d) (ω : Ω) : Jet d := (φ s t ω x, J s t ω x)
  have hX (s t : ℝ≥0) (hst : s ≤ t) (x : E d) : Measurable (X s t x) :=
    (hm s t hst x).1.prodMk (hm s t hst x).2
  obtain ⟨B, hB⟩ := forward_bounded_multiplier hg Λ
  obtain ⟨C, hC⟩ := exists_forwardEuler_moment_bounds hd hQ hW Λ B hq
  let ν (s t : ℝ≥0) (n : ℕ) := gridOn s t (n + 1)
  have hν {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : IsFlowPartition s t (ν s t n) :=
    isFlowPartition_gridOn hst n.succ_pos
  have hνmesh (s t : ℝ≥0) : Tendsto (fun n => (mesh (ν s t n) : ℝ)) atTop (𝓝 0) :=
    tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  have hF {s t : ℝ≥0} {π : List ℝ≥0} (hπ : IsFlowPartition s t π) (x : E d) :
      Measurable (F π x) := by
    let h := hW.isFlowDriver_forward hd hQ s t
    exact (((h.measurable_flowEuler_band (b := b) le_rfl (fun _ => hπ.mem_Icc)).comp
      ((measurable_id'' (h.le t)).prodMk measurable_const))).prodMk
      ((h.measurable_fderiv_flowEuler_band (b := b) le_rfl (fun _ => hπ.mem_Icc)).comp
        ((measurable_id'' (h.le t)).prodMk measurable_const))
  have hone (r s t : ℝ≥0) (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ Λ) (x y : E d) :
      (pairMoment P q (X r t x) (X r s x) ≤ (C : ℝ≥0∞) * edist t s ^ ((q : ℝ) / 2)) ∧
      (pairMoment P q (X r t x) (X s t x) ≤ (C : ℝ≥0∞) * edist s r ^ ((q : ℝ) / 2)) ∧
      (pairMoment P q (X s t x) (X s t y) ≤ (C : ℝ≥0∞) * edist x y ^ q) := by
    let π := ν r s
    let ρ := ν s t
    let ωπ (n : ℕ) := π n ++ (ρ n).tail
    have hπ := hν hrs
    have hρ := hν hst
    have hωπ (n : ℕ) := (hπ n).split_append (hρ n)
    have hωmesh := flowPartition_tendsto_mesh_split_append hπ hρ (hνmesh r s) (hνmesh s t)
    have hcon := hlim r t (hrs.trans hst) x ωπ hωπ hωmesh
    have hex (n : ℕ) := hC (b := b) hB hrs hst ht (hπ n) (hρ n) x y
    exact ⟨pairMoment_le_of_tendstoInMeasure hcon (hlim r s hrs x π hπ (hνmesh r s))
      (fun n => hF (hωπ n) x) (fun n => hF (hπ n) x) (hX r t (hrs.trans hst) x) (hX r s hrs x)
      (fun n => (hex n).1),
      pairMoment_le_of_tendstoInMeasure hcon (hlim s t hst x ρ hρ (hνmesh s t))
        (fun n => hF (hωπ n) x) (fun n => hF (hρ n) x) (hX r t (hrs.trans hst) x) (hX s t hst x)
        (fun n => (hex n).2.1),
      pairMoment_le_of_tendstoInMeasure (hlim s t hst x ρ hρ (hνmesh s t))
        (hlim s t hst y ρ hρ (hνmesh s t)) (fun n => hF (hρ n) x) (fun n => hF (hρ n) y)
        (hX s t hst x) (hX s t hst y) (fun n => (hex n).2.2.1)⟩
  let N : ℝ≥0 := 2 ^ (q - 1)
  have hN : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
    dsimp only [N]
    push_cast
    exact one_le_pow₀ (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
  refine ⟨N * N * C, ?_⟩
  have main (s t s' t' : ℝ≥0) (hst : s ≤ t) (hs't' : s' ≤ t') (ht : t ≤ Λ) (ht' : t' ≤ Λ)
      (hss' : s ≤ s') (x y : E d) :
      pairMoment P q (X s t x) (X s' t' y) ≤
        ((N * N * C : ℝ≥0) : ℝ≥0∞) *
          (edist s s' ^ ((q : ℝ) / 2) + edist t t' ^ ((q : ℝ) / 2) + edist x y ^ q) := by
    have hst' := hss'.trans hs't'
    have h₁ : pairMoment P q (X s t x) (X s t' x) ≤ (C : ℝ≥0∞) * edist t t' ^ ((q : ℝ) / 2) := by
      rcases le_total t t' with h | h
      · rw [pairMoment_comm, edist_comm]
        exact (hone s t t' hst h ht' x x).1
      · exact (hone s t' t hst' h ht x x).1
    have h₂ := (hone s s' t' hss' hs't' ht' x x).2.1
    rw [edist_comm s' s] at h₂
    have h₃ := (hone s' s' t' le_rfl hs't' ht' x y).2.2
    have hq₁ : 1 ≤ q := by omega
    refine (pairMoment_triangle hq₁ (hX s t hst x) (hX s t' hst' x) (hX s' t' hs't' y)).trans ?_
    have hinner := (pairMoment_triangle hq₁ (hX s t' hst' x) (hX s' t' hs't' x)
      (hX s' t' hs't' y)).trans (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by positivity))
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ hinner) (by positivity)).trans ?_
    push_cast
    change (N : ℝ≥0∞) * (_ + (N : ℝ≥0∞) * _) ≤ _
    have hweak : (C : ℝ≥0∞) * edist t t' ^ ((q : ℝ) / 2) ≤
        (N : ℝ≥0∞) * ((C : ℝ≥0∞) * edist t t' ^ ((q : ℝ) / 2)) := by
      conv_lhs => rw [← one_mul ((C : ℝ≥0∞) * _)]
      gcongr
    refine (mul_le_mul_of_nonneg_left (add_le_add hweak le_rfl) (by positivity)).trans_eq ?_
    ring
  intro s t s' t' hst hs't' ht ht' x y
  change pairMoment P q (X s t x) (X s' t' y) ≤ _
  rcases le_total s s' with h | h
  · exact main s t s' t' hst hs't' ht ht' h x y
  · rw [pairMoment_comm, edist_comm s s', edist_comm t t', edist_comm x y]
    exact main s' t' s t hs't' hst ht' ht h y x

end MatrixChaos
