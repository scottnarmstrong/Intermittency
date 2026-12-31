module

public import MatrixChaos.Composition.Smooth.Version.Level
public import MatrixChaos.Composition.Smooth.Version.Driver
public import MatrixChaos.Composition.Forward.Version
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Smooth.Version.Tower
import MatrixChaos.Common.KolmogorovC1.Indistinguishable
import MatrixChaos.Composition.Driver.Euler
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # The flow started at time `0` is `C^K`, almost surely, for every `K`

The jets `D^rφ_{0,t}` are the `L^q` limits of the jets of the dyadic Euler compositions
(`exists_limit_iteratedFDeriv`), and their coordinates on basis tuples have `C¹` versions
(`exists_level_version`, from the Kolmogorov bounds of `Version/Limits.lean`). The versions of consecutive
levels are indistinguishable (they are continuous and agree a.s. at each rational point), so almost surely they
form a tower of coordinate derivatives (`contDiff_of_coordinate_tower`) starting from the `C¹` version of the
flow itself (`exists_forward_C1_version`) (`sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}

omit [IsProbabilityMeasure P] in
/-- Two `L^q` limits of the same sequence agree a.s. -/
private theorem ae_eq_of_limits_eLpNorm {G : Type*} [NormedAddCommGroup G] {U : ℕ → Ω → G}
    {u v : Ω → G} {q : ℕ} (hq : 1 ≤ q)
    (hU : Tendsto (fun n => eLpNorm (fun ω => U n ω - u ω) q P) atTop (𝓝 0))
    (hV : Tendsto (fun n => eLpNorm (fun ω => U n ω - v ω) q P) atTop (𝓝 0)) : u =ᵐ[P] v := by
  have h := eLpNorm_sub_le_of_tendsto (l := atTop) (U := U) (V := U) hq hU hV (c := 0) fun n => by
    simp
  have h0 : eLpNorm (fun ω => u ω - v ω) q P = 0 := le_antisymm h zero_le
  rw [eLpNorm_eq_zero_iff (by exact_mod_cast (by omega : q ≠ 0))] at h0
  filter_upwards [h0] with ω hω
  exact sub_eq_zero.1 hω

/-- A norm-dominated family tends to `0` in `L^p` if the dominating family does in `L^q`, `p ≤ q`. -/
private theorem tendsto_eLpNorm_of_dominated {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {A : ℕ → Ω → G} {B : ℕ → Ω → H} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hA : Tendsto (fun n => eLpNorm (A n) q P) atTop (𝓝 0)) (hB : ∀ n ω, ‖B n ω‖ ≤ ‖A n ω‖)
    (hBm : ∀ n, AEStronglyMeasurable (B n) P) :
    Tendsto (fun n => eLpNorm (B n) p P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le)
    fun n => (eLpNorm_mono (hBm n) (hB n)).trans (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- The `L^q` limits of the jets of the dyadic Euler compositions of the flow, of every order `1 ≤ m ≤ K`. -/
private theorem exists_jet_limits (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    (hg : Continuous g) (K q : ℕ) :
    ∃ L : (m : ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
        ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      ∀ m, 1 ≤ m → m ≤ K → IsJetLimit P (fun u ω y => -W u ω y) (fun a _ => Real.sqrt (g a)) q m (L m) := by
  classical
  have hκ : Continuous fun a => Real.sqrt (g a) := Real.continuous_sqrt.comp hg
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') :
      ∃ τ ∈ Icc a a', (fun (a : ℝ≥0) (_ : ℝ≥0) => Real.sqrt (g a)) a a' = Real.sqrt (g τ) :=
    ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
  have hex (m : ℕ) (t : ℝ≥0) : ∃ L : Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      1 ≤ m → m ≤ K → StronglyMeasurable (Function.uncurry L) ∧
        ∀ x, ∀ π : ℕ → List ℝ≥0, (∀ n, IsFlowPartition 0 t (π n)) →
          Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) →
          Tendsto (fun n => eLpNorm (fun ω => iteratedFDeriv ℝ m
            (flowEuler (fun u ω y => -W u ω y) (fun a _ => Real.sqrt (g a)) (π n) ω) x - L ω x)
              q P) atTop (𝓝 0) := by
    by_cases hm : 1 ≤ m ∧ m ≤ K
    · obtain ⟨L, hLm, hL, -⟩ := (hW.isFlowDriverK_forward hd hQ K 0 t).exists_limit_iteratedFDeriv hκ hb
        le_rfl zero_le le_rfl hm.1 hm.2
      exact ⟨L, fun _ _ => ⟨hLm, fun x π hπ hmπ => (hL x q (ENNReal.natCast_ne_top q)).2 atTop π
        (Eventually.of_forall hπ) hmπ⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 => (hm ⟨h1, h2⟩).elim⟩
  choose L hL using fun m t => hex m t
  refine ⟨fun m t => L m t, fun m hm1 hmK => ⟨fun t x => ?_, fun t x π hπ hmπ => ?_⟩⟩
  · exact ((hL m t hm1 hmK).1.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact (hL m t hm1 hmK).2 x π hπ hmπ

/-- The Jacobian limit and the `L^q` limit of the first jets are a.s. equal in the coordinate `e_j`. -/
private theorem ae_eq_jacobian_level_one (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (K : ℕ) {q : ℕ} {t : ℝ≥0}
    {L1 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 1 => EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hL1 : IsJetLimit P (fun u ω y => -W u ω y) (fun a _ => Real.sqrt (g a)) q 1 L1)
    (a : Fin 0 → Fin d) (j : Fin d) (hq : 2 ≤ q) {x : EuclideanSpace ℝ (Fin d)}
    {Jt : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hJm : Measurable Jt)
    (hJ : Tendsto (fun n : ℕ => eLpNorm (fun ω => fderiv ℝ (compEulerFlow W g 0 t (2 ^ n) ω) x - Jt ω)
      2 P) atTop (𝓝 0)) :
    (fun ω => Jt ω (EuclideanSpace.single j 1)) =ᵐ[P]
      fun ω => L1 t ω x (btup (Fin.cons j a : Fin 1 → Fin d)) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hgrid (n : ℕ) : IsFlowPartition 0 t (gridOn 0 t (2 ^ n)) :=
    isFlowPartition_gridOn zero_le (by positivity)
  have hUm (n : ℕ) : AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ 1
      (flowEuler (fun u ω y => -W u ω y) (fun a _ => Real.sqrt (g a)) (gridOn 0 t (2 ^ n)) ω) x
        (btup (Fin.cons j a : Fin 1 → Fin d))) P :=
    ((ContinuousMultilinearMap.apply ℝ _ _ (btup (Fin.cons j a : Fin 1 → Fin d))).continuous.comp_stronglyMeasurable
      (((hW.isFlowDriverK_forward hd hQ K 1 0).stronglyMeasurable_iteratedFDeriv_flowEuler
        (by omega) _ _).comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have e (n : ℕ) (ω : Ω) : iteratedFDeriv ℝ 1 (flowEuler (fun u ω y => -W u ω y)
      (fun a _ => Real.sqrt (g a)) (gridOn 0 t (2 ^ n)) ω) x (btup (Fin.cons j a : Fin 1 → Fin d)) =
      fderiv ℝ (compEulerFlow W g 0 t (2 ^ n) ω) x (EuclideanSpace.single j 1) := by
    rw [compEulerFlow_eq_flowEuler W g 0 t (2 ^ n) (by positivity), iteratedFDeriv_one_apply]
    simp [btup]
  refine ae_eq_of_limits_eLpNorm (q := 2) one_le_two (tendsto_eLpNorm_of_dominated le_rfl hJ
      (fun n ω => ?_) fun n => (hUm n).sub
        ((ContinuousLinearMap.apply ℝ _ _).continuous.measurable.comp hJm).aestronglyMeasurable)
    (tendsto_eLpNorm_of_dominated (by exact_mod_cast hq)
        (hL1.2 t x _ hgrid (tendsto_mesh_gridOn hpow 0 t))
        (fun n ω => ?_) fun n => (hUm n).sub
          ((ContinuousMultilinearMap.apply ℝ _ _ _).continuous.comp_aestronglyMeasurable (hL1.1 t x)))
  · show ‖_ - Jt ω (EuclideanSpace.single j 1)‖ ≤ _
    rw [e n ω, ← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simp)
  · simpa only [← sub_apply] using norm_btup_apply_le _ _

/-- **The flow started at time `0` is `C^{K+1}` for every `t`, almost surely.** -/
theorem ae_contDiff_zero_compFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : Continuous g) (hφ : IsCompFlow P W g φ) (K : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContDiff ℝ ((K + 1 : ℕ) : WithTop ℕ∞) (φ 0 t ω) := by
  classical
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ω y => -W u ω y
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun a _ => Real.sqrt (g a)
  have hκ : Continuous fun a => Real.sqrt (g a) := Real.continuous_sqrt.comp hg
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') : ∃ τ ∈ Icc a a', b a a' = Real.sqrt (g τ) :=
    ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
  let q : ℕ := 2 * (d + 3)
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hp : 2 * ((d : ℝ) + 2) < (q : ℝ) := by
    dsimp [q]
    push_cast
    linarith
  obtain ⟨L, hL⟩ := exists_jet_limits hd hQ hW hg (K + 2) q
  have hlev : ∀ (r : ℕ) (a : Fin r → Fin d), ∃ (Fb : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (Jb : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      1 ≤ r → r ≤ K + 1 → IsLevelVersion P a (L r) (L (r + 1)) Fb Jb := by
    intro r a
    by_cases hr : 1 ≤ r ∧ r ≤ K + 1
    · obtain ⟨Fb, Jb, hv⟩ := exists_level_version (k := K + 2)
        (fun Λ => hW.isFlowDriverK_forward hd hQ (K + 2) 0 Λ) hκ hb hq hp hr.1 (by omega)
        (hL r hr.1 (by omega)) (hL (r + 1) (by omega) (by omega)) a
      exact ⟨Fb, Jb, fun _ _ => hv⟩
    · exact ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun h1 h2 => (hr ⟨h1, h2⟩).elim⟩
  choose Fb Jb hFJ using hlev
  obtain ⟨φ0, J0, hm0, hmJ0, hc0, hcJ0, hd0, he0⟩ := exists_forward_C1_version hd hQ hW hg
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hgrid (n : ℕ) (t : ℝ≥0) : IsFlowPartition 0 t (gridOn 0 t (2 ^ n)) :=
    isFlowPartition_gridOn zero_le (by positivity)
  -- the flow itself
  have ev0 : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → ∀ x, φ s t ω x = φ0 s t ω x :=
    ae_eq_of_continuousOn_of_forall_rat hφ.continuous hc0 fun s t hst x =>
      ae_eq_of_limits_eLpNorm (q := 2) one_le_two (hφ.tendsto_euler _ _ (by exact_mod_cast hst) _).2
        (he0 _ _ (by exact_mod_cast hst) _).2.1
  -- from the level `0` to the level `1`
  have hpt1 (j : Fin d) (a : Fin 0 → Fin d) (s t : ℝ≥0) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
      (fun ω => J0 0 t ω x (EuclideanSpace.single j 1)) =ᵐ[P] fun ω => Fb 1 (Fin.cons j a) s t ω x :=
    (ae_eq_jacobian_level_one hd hQ hW K (hL 1 le_rfl (by omega)) a j hq
      (hmJ0 0 t x) (he0 0 t zero_le x).2.2).trans
      ((hFJ 1 (Fin.cons j a) le_rfl (by omega)).2.2.2 s t x hst).1.symm
  have ev1 : ∀ᵐ ω ∂P, ∀ (j : Fin d) (a : Fin 0 → Fin d) (s t : ℝ≥0), s ≤ t → ∀ x,
      J0 0 t ω x (EuclideanSpace.single j 1) = Fb 1 (Fin.cons j a) s t ω x := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro a
    exact ae_eq_of_continuousOn_of_forall_rat (X := fun s t ω x => J0 0 t ω x (EuclideanSpace.single j 1))
      (fun ω => (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j 1)).continuous.comp_continuousOn
        ((hcJ0 ω).comp (by fun_prop : Continuous fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
          ((0 : ℝ≥0), p.2.1, p.2.2)).continuousOn (fun p _ => show (0 : ℝ≥0) ≤ p.2.1 from zero_le)))
      (hFJ 1 (Fin.cons j a) le_rfl (by omega)).1 |> fun hh => hh fun s t hst x => hpt1 j a _ _ (by exact_mod_cast hst) _
  -- from the level `r` to the level `r + 1`
  have evr : ∀ᵐ ω ∂P, ∀ (r : ℕ) (a : Fin r → Fin d) (j : Fin d), 1 ≤ r → r + 1 ≤ K + 1 →
      ∀ s t, s ≤ t → ∀ x, Jb r a s t ω x (EuclideanSpace.single j 1) =
        Fb (r + 1) (Fin.cons j a) s t ω x := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro j
    by_cases hr : 1 ≤ r ∧ r + 1 ≤ K + 1
    · have hv := hFJ r a hr.1 (by omega)
      have hv1 := hFJ (r + 1) (Fin.cons j a) (by omega) hr.2
      have hptr (s t : ℝ≥0) (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
          (fun ω => Jb r a s t ω x (EuclideanSpace.single j 1)) =ᵐ[P]
            fun ω => Fb (r + 1) (Fin.cons j a) s t ω x :=
        ((hv.2.2.2 s t x hst).2 j).trans (hv1.2.2.2 s t x hst).1.symm
      filter_upwards [ae_eq_of_continuousOn_of_forall_rat (X := fun s t ω x => Jb r a s t ω x (EuclideanSpace.single j 1))
        (Y := Fb (r + 1) (Fin.cons j a))
        (fun ω => (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single j 1)).continuous.comp_continuousOn (hv.2.1 ω))
        (hv1.1) fun s t hst x => hptr _ _ (by exact_mod_cast hst) _] with ω hω
      exact fun _ _ s t hst x => hω s t hst x
    · exact ae_of_all _ fun ω h1 h2 => (hr ⟨h1, h2⟩).elim
  filter_upwards [ev0, ev1, evr] with ω h0 h1 h2 t
  have hφt : φ 0 t ω = φ0 0 t ω := funext (h0 0 t zero_le)
  rw [hφt]
  let Ψ : (r : ℕ) → (Fin r → Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun r a => match r, a with
      | 0, _ => φ0 0 t ω
      | r + 1, a => Fb (r + 1) a 0 t ω
  let Ξ : (r : ℕ) → (Fin r → Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun r a => match r, a with
      | 0, _ => J0 0 t ω
      | r + 1, a => Jb (r + 1) a 0 t ω
  refine contDiff_of_coordinate_tower (k := K + 1) Ψ Ξ (fun r hrk a x => ?_) (fun r hrk a j x => ?_)
    (fun a => ?_) Fin.elim0
  · rcases r with _ | r
    · exact hd0 ω 0 t zero_le x
    · exact (hFJ (r + 1) a (by omega) (by omega)).2.2.1 ω 0 t zero_le x
  · rcases r with _ | r
    · exact h1 j a 0 t zero_le x
    · exact h2 (r + 1) a j (by omega) (by omega) 0 t zero_le x
  · exact ((hFJ (K + 1) a (by omega) le_rfl).1 ω).comp_continuous (f := fun x => ((0 : ℝ≥0), t, x))
      (by fun_prop) (fun x => show (0 : ℝ≥0) ≤ t from zero_le)

end MatrixChaos
