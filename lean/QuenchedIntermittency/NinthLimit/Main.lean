module

public import QuenchedIntermittency.Frozen.centralNinthLimit_spec
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
import AnomalousScaling.Prelim.Pullback.Solution
import IntermittentField.Signed.Ninth.Main
import IntermittentField.Signed.Ninth.Meas
import IntermittentField.Signed.Dual.Calculus
import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Composition.BackInv.Assembly.Net
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Sobolev.Basic.Test
import QuenchedIntermittency.Flat.NoFlat.Open
import IntermittentField.Signed.NinthId.Grad
import IntermittentField.Signed.NinthId.Sel
import IntermittentField.Signed.NinthId.Pairing
import IntermittentField.Signed.Dual.VecMulVec
import IntermittentField.Signed.Lift.Local
import IntermittentField.Frozen.inviscidSolution_sobolev
import IntermittentField.Inviscid.Cells.Mean
import Mathlib.Analysis.MeanInequalities

/-! Theorem 3.7, last sentence (`01-statements.tex:193`, `07-flat.tex:107`). The matrix limit is the sum of the
basis-direction limits. Their gradient identities identify every slope on one event. -/

public section

open MeasureTheory Homogenization Filter Topology Matrix MatrixChaos Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

private theorem pairing_sum [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (Φ : CnTest d) :
    centralNinthPairing ν ω Φ = ∑ k : Fin d, cnlim_L (Pi.single k 1) ν ω Φ := by
  classical
  have hentry (k i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      cnlim_F (Pi.single k 1) ν ω x i j =
        if j = k then (cube (0 : Vec d) (-2)).indicator (gradMatrix ν.2 0 ω)
          (WithLp.ofLp x) i j else 0 := by
    rw [cnlim_F_apply]
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
    · by_cases hj : j = k
      · subst j
        simp [hx, Pi.single_apply, cnlim_col]
      · simp [hx, Pi.single_apply, hj]
    · simp [Set.indicator_of_notMem hx]
  have hsum (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      ∑ k : Fin d, Φ i j x * cnlim_F (Pi.single k 1) ν ω x i j =
        Φ i j x * (cube (0 : Vec d) (-2)).indicator (gradMatrix ν.2 0 ω)
          (WithLp.ofLp x) i j := by
    simp [hentry, mul_ite, Finset.sum_ite_eq]
  have hp (k : Fin d) : cnlim_L (Pi.single k 1) ν ω Φ =
      ∫ x, ∑ i, ∑ j, Φ i j x * cnlim_F (Pi.single k 1) ν ω x i j := by
    rw [cnlim_L_eq_integral, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      cnlim_integrable_F (Pi.single k 1) ν ω i j (Φ i j).continuous)]
    exact Finset.sum_congr rfl fun i _ ↦
      (integral_finsetSum _ fun j _ ↦ cnlim_integrable_F (Pi.single k 1) ν ω i j (Φ i j).continuous).symm
  simp only [centralNinthPairing, funPairing, testMatrix, frob_eq_sum_entries, Matrix.of_apply, hp]
  calc
    _ = ∫ x, ∑ k : Fin d, ∑ i, ∑ j, Φ i j x * cnlim_F (Pi.single k 1) ν ω x i j := by
      apply integral_congr_ae
      filter_upwards with x
      calc
        _ = ∑ i, ∑ j, ∑ k : Fin d, Φ i j x * cnlim_F (Pi.single k 1) ν ω x i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hsum x i j).symm
        _ = ∑ i, ∑ k : Fin d, ∑ j, Φ i j x * cnlim_F (Pi.single k 1) ν ω x i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := integral_finsetSum _ (fun k _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ cnlim_integrable_F (Pi.single k 1) ν ω i j (Φ i j).continuous)

private theorem lin_pairing [NeZero d] (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    IsLinearMap ℝ (centralNinthPairing ν ω) := by
  refine ⟨fun Φ Ψ ↦ ?_, fun c Φ ↦ ?_⟩
  · simp only [pairing_sum, (cnlim_isLinearMap_L _ ν ω).map_add, Finset.sum_add_distrib]
  · simp only [pairing_sum, (cnlim_isLinearMap_L _ ν ω).map_smul, Finset.smul_sum]

private theorem norm_sub_le (s : ℝ) (A B C : CnTest d → ℝ) :
    sobolevNegNorm s (fun Φ ↦ A Φ - C Φ) ≤
      sobolevNegNorm s (fun Φ ↦ A Φ - B Φ) + sobolevNegNorm s (fun Φ ↦ B Φ - C Φ) := by
  have he : (fun Φ ↦ A Φ - B Φ) + (fun Φ ↦ B Φ - C Φ) = (fun Φ ↦ A Φ - C Φ) :=
    funext fun Φ ↦ sub_add_sub_cancel (A Φ) (B Φ) (C Φ)
  rw [← he]
  exact sobolevNegNorm_add_le s _ _

private theorem norm_sub_comm (s : ℝ) (A B : CnTest d → ℝ) :
    sobolevNegNorm s (fun Φ ↦ A Φ - B Φ) = sobolevNegNorm s (fun Φ ↦ B Φ - A Φ) := by
  unfold sobolevNegNorm
  simp only [enorm_sub_rev (a := A _) (b := B _)]

private theorem norm_sum_le {ι : Type*} (s : ℝ) (t : Finset ι) (A : ι → CnTest d → ℝ) :
    sobolevNegNorm s (fun Φ ↦ ∑ i ∈ t, A i Φ) ≤ ∑ i ∈ t, sobolevNegNorm s (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [sobolevNegNorm]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (sobolevNegNorm_add_le s (A i) _).trans (add_le_add le_rfl ih)

private theorem ae_error_sequence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {l : Filter ι} [l.NeBot] (D : ι → Ω → ℝ≥0∞)
    (hm : ∀ a, AEMeasurable (D a) P)
    (h : Tendsto (fun a ↦ ∫⁻ ω, D a ω ∂P) l (𝓝 0)) :
    ∃ a : ℕ → ι, ∀ᵐ ω ∂P, Tendsto (fun n ↦ D (a n) ω) atTop (𝓝 0) := by
  choose a ha using fun n : ℕ ↦
    (h.eventually (gt_mem_nhds (ENNReal.pow_pos
      (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n : 0 < (2⁻¹ : ℝ≥0∞) ^ n))).exists
  let U n := (hm (a n)).mk (D (a n))
  have hU : ∀ᵐ ω ∂P, ∀ n, D (a n) ω = U n ω :=
    ae_all_iff.2 fun n ↦ (hm (a n)).ae_eq_mk
  have ht := ae_tendsto_zero_of_lintegral_le (fun n ↦ (hm (a n)).measurable_mk)
    (c := 1) ENNReal.one_ne_top (U := U) (P := P) (fun n ↦ by
      rw [← lintegral_congr_ae (hm (a n)).ae_eq_mk, mul_one, ENNReal.inv_pow]
      exact (ha n).le)
  refine ⟨a, ?_⟩
  filter_upwards [hU, ht] with ω he hω
  exact hω.congr (fun n ↦ (he n).symm)

private theorem matrix_limit_unique [NeZero d] {M : ABKModel d} {γ : ℝ}
    {T U : (ℤ → ShellField d) → CnTest d → ℝ}
    (hT : IsCentralNinthLimit M γ T) (hU : IsCentralNinthLimit M γ U) :
    T =ᵐ[M.P.toMeasure] U := by
  let s := γ / 2 + 1
  have hs : γ / 2 < s := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨hmT, htT⟩ := hT.2 s hs 1 le_rfl
  obtain ⟨hmU, htU⟩ := hU.2 s hs 1 le_rfl
  let D ν ω := sobolevNegNorm s (fun Φ ↦ centralNinthPairing ν ω Φ - T ω Φ) +
    sobolevNegNorm s (fun Φ ↦ centralNinthPairing ν ω Φ - U ω Φ)
  have hm ν : AEMeasurable (D ν) M.P.toMeasure := (hmT ν).add (hmU ν)
  have ht : Tendsto (fun ν ↦ ∫⁻ ω, D ν ω ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [D, lintegral_add_left' (hmT _), ENNReal.rpow_one, add_zero] using htT.add htU
  have hbot : NeBot (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}) :=
    comap_coe_neBot_of_le_principal (s := Ioi (0 : ℝ)) inf_le_right
  obtain ⟨ν, hν⟩ := ae_error_sequence D hm ht
  filter_upwards [hν] with ω hω
  have hz : sobolevNegNorm s (fun Φ ↦ T ω Φ - U ω Φ) = 0 := by
    apply le_antisymm _ zero_le
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hω fun n ↦ ?_
    simpa only [D, norm_sub_comm s (T ω) (centralNinthPairing (ν n) ω)] using
      norm_sub_le s (T ω) (centralNinthPairing (ν n) ω) (U ω)
  funext Φ
  have he := enorm_le_sobolevNegNorm (s := s) (L := fun Ψ ↦ T ω Ψ - U ω Ψ)
    (fun c Ψ ↦ by rw [(hT.1 ω).map_smul, (hU.1 ω).map_smul, smul_eq_mul, smul_eq_mul, mul_sub]) Φ
  rw [hz, mul_zero, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at he
  exact he

private theorem matrix_limit_of_basis [NeZero d] {M : ABKModel d} {γ : ℝ}
    (T : Fin d → (ℤ → ShellField d) → CnTest d → ℝ)
    (hT : ∀ k s, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → cnlim_IsLimit M (Pi.single k 1) (T k) s p) :
    IsCentralNinthLimit M γ (fun ω Φ ↦ ∑ k, T k ω Φ) := by
  have hlin k ω := (hT k (γ / 2 + 1) (lt_add_of_pos_right _ zero_lt_one) 1 le_rfl).1 ω
  refine ⟨fun ω ↦ ⟨fun Φ Ψ ↦ ?_, fun c Φ ↦ ?_⟩, fun s hs p hp ↦ ?_⟩
  · simp only [(hlin _ ω).map_add, Finset.sum_add_distrib]
  · simp only [(hlin _ ω).map_smul, Finset.smul_sum]
  let L := centralNinthPairing (d := d)
  let U ω Φ := ∑ k, T k ω Φ
  let E ν ω := sobolevNegNorm s (fun Φ ↦ L ν ω Φ - U ω Φ)
  let N (k : Fin d) (ν : {v : ℝ // 0 < v}) ω :=
    sobolevNegNorm s (fun Φ ↦ cnlim_L (Pi.single k 1) ν ω Φ - T k ω Φ)
  have hE ν ω : E ν ω ≤ ∑ k, N k ν ω := by
    simpa only [E, N, L, U, pairing_sum, Finset.sum_sub_distrib] using
      norm_sum_le s Finset.univ (fun k Φ ↦ cnlim_L (Pi.single k 1) ν ω Φ - T k ω Φ)
  have hm k ν : AEMeasurable (N k ν) M.P.toMeasure := (hT k s hs 1 le_rfl).2.1 ν
  have ht (p : ℝ) (hp : 1 ≤ p) : Tendsto (fun ν ↦ ∑ k, ∫⁻ ω, N k ν ω ^ p ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ ↦ (hT k s hs p hp).2.2)
  have hlim (p : ℝ) (hp : 1 ≤ p) : Tendsto (fun ν ↦ ∫⁻ ω, E ν ω ^ p ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    let C : ℝ≥0∞ := (d : ℝ≥0∞) ^ (p - 1)
    have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (ENNReal.natCast_ne_top d)
    have hc := ENNReal.Tendsto.const_mul (ht p hp) (Or.inr hC)
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ zero_le) fun ν ↦ ?_
    calc
      (∫⁻ ω, E ν ω ^ p ∂M.P.toMeasure) ≤
          ∫⁻ ω, C * (∑ k, N k ν ω ^ p) ∂M.P.toMeasure := by
        apply lintegral_mono
        intro ω
        refine (ENNReal.rpow_le_rpow (hE ν ω) (zero_le_one.trans hp)).trans ?_
        simpa only [C, Finset.card_univ, Fintype.card_fin] using
          ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun k ↦ N k ν ω) hp
      _ = _ := by
        rw [lintegral_const_mul' _ _ hC, lintegral_finsetSum' _ fun k _ ↦ (hm k ν).pow_const p]
  -- Approximate each dual norm by measurable norms of differences of viscous pairings.
  refine ⟨fun ν ↦ ?_, hlim p hp⟩
  have hbot : NeBot (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}) :=
    comap_coe_neBot_of_le_principal (s := Ioi (0 : ℝ)) inf_le_right
  have hsum : Tendsto (fun μ ↦ ∫⁻ ω, (∑ k, N k μ ω) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [ENNReal.rpow_one, ← lintegral_finsetSum' _ (fun k _ ↦ hm k _)] using ht 1 le_rfl
  obtain ⟨μ, hμ⟩ := ae_error_sequence (fun μ ω ↦ ∑ k, N k μ ω)
    (fun μ ↦ by
      convert Finset.aemeasurable_sum Finset.univ (fun k _ ↦ hm k μ) using 1
      exact funext fun ω ↦ (Finset.sum_apply ω Finset.univ (fun k ↦ N k μ)).symm) hsum
  let B n ω := sobolevNegNorm s (fun Φ ↦ L ν ω Φ - L (μ n) ω Φ)
  have hBm n : AEMeasurable (B n) M.P.toMeasure :=
    RandDist.aemeasurable_sobolevNegNorm s
      (fun Φ ↦ by
        simp only [L, pairing_sum]
        exact (Finset.measurable_sum _ fun k _ ↦ cnlim_measurable_L (Pi.single k 1) ν Φ).sub
          (Finset.measurable_sum _ fun k _ ↦ cnlim_measurable_L (Pi.single k 1) (μ n) Φ))
      (Eventually.of_forall fun ω ↦ by
        simp only [L, pairing_sum]
        exact (continuous_finsetSum _ fun k _ ↦ cnlim_continuous_L (Pi.single k 1) ν ω).sub
          (continuous_finsetSum _ fun k _ ↦ cnlim_continuous_L (Pi.single k 1) (μ n) ω))
  refine (AEMeasurable.liminf hBm).congr ?_
  filter_upwards [hμ] with ω hω
  have hsmall : Tendsto (fun n ↦ E (μ n) ω) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ ↦ zero_le)
      (fun n ↦ hE (μ n) ω)
  have htest (Φ : CnTest d) : Tendsto (fun n ↦ L (μ n) ω Φ) atTop (𝓝 (U ω Φ)) := by
    apply tendsto_iff_enorm_sub_tendsto_zero.2
    have hmul := ENNReal.Tendsto.const_mul hsmall (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (sobolevNormSq_lt_top s Φ).ne))
    rw [mul_zero] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le) fun n ↦ ?_
    exact enorm_le_sobolevNegNorm (L := fun Ψ ↦ L (μ n) ω Ψ - U ω Ψ)
      (fun c Ψ ↦ by
        simp only [L, U, (lin_pairing (μ n) ω).map_smul, (hlin _ ω).map_smul,
          smul_eq_mul, mul_sub, Finset.mul_sum]) Φ
  change liminf (fun n ↦ B n ω) atTop = E ν ω
  apply le_antisymm
  · have hupper := (tendsto_const_nhds (x := E ν ω)).add hsmall
    rw [add_zero] at hupper
    rw [← hupper.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ by
      simpa only [E, B, norm_sub_comm s (U ω) (L (μ n) ω)] using
        norm_sub_le s (L ν ω) (U ω) (L (μ n) ω))
  · exact sgdual_le_liminf (fun Φ ↦ tendsto_const_nhds.sub (htest Φ))

private theorem basis_unit (k : Fin d) : vecDot (Pi.single k 1 : Vec d) (Pi.single k 1) = 1 := by
  classical
  unfold vecDot
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem matrix_limit_germ [NeZero d] {M : ABKModel d} {γ : ℝ}
    {U : (ℤ → ShellField d) → CnTest d → ℝ} (hU : IsCentralNinthLimit M γ U) :
    ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
      ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G :=
  ⟨(U : Germ (ae M.P.toMeasure) (CnTest d → ℝ)), ⟨U, hU, rfl⟩,
    fun _ ⟨_, hV, hG⟩ ↦ hG.symm.trans (Germ.coe_eq.2 (matrix_limit_unique hV hU))⟩

/-- Existence and uniqueness of the simultaneous central-ninth limit as an a.e. class. -/
theorem qininthW_wellDefined (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G := by
  let : NeZero d := ⟨by omega⟩
  classical
  obtain ⟨γA, hγA, h⟩ := cnlim_isLimit d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  choose T hT using fun k : Fin d ↦ h γ hγ hle M hM hrot (Pi.single k 1) (basis_unit k)
  exact matrix_limit_germ (matrix_limit_of_basis T hT)

private theorem endpoint_of_columns [NeZero d] {γ : ℝ} (hγ : 0 < γ) (ω : ℤ → ShellField d)
    (T : Fin d → CnTest d → ℝ) (hlin : ∀ k, IsLinearMap ℝ (T k))
    (hgrad : ∀ (k i j : Fin d) (φ : TestFunction (⊤ : TopologicalSpace.Opens
      (EuclideanSpace ℝ (Fin d))) ℝ ⊤), tsupport φ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2) →
      T k (Pi.single i (Pi.single j φ)) =
        -((Pi.single k (1 : ℝ) : Vec d) j * ∫ x : EuclideanSpace ℝ (Fin d),
          inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) *
            fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1)))
    (hcont : ∀ ξ : Vec d, Continuous (inviscidSolution 0 ξ ω))
    (hcomb : ∀ ξ : Vec d, inviscidSolution 0 ξ ω = ∑ k, ξ k • inviscidSolution 0 (Pi.single k 1) ω)
    (ξ : Vec d) (hξ : ξ ≠ 0)
    (hfail : ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2)
      ⟨cube (0 : Vec d) (-2), (cube_isDomain 0 (-2)).1⟩ (inviscidSolution 0 ξ ω)) :
    sobolevNegNorm (γ / 2) (fun Φ ↦ ∑ k, T k (fun i j ↦ ξ j • ∑ a, ξ a • Φ i a)) = ⊤ := by
  classical
  obtain ⟨j₀, _⟩ := Function.ne_iff.1 hξ
  let ℓ (ψ : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :=
    ∑ k, T k (fun i j ↦ ξ j • ψ i)
  have hℓ : IsLinearMap ℝ ℓ := by
    refine ⟨fun ψ θ ↦ ?_, fun c ψ ↦ ?_⟩
    · have he : (fun i j ↦ ξ j • (ψ + θ) i) =
          (fun i j ↦ ξ j • ψ i) + (fun i j ↦ ξ j • θ i) := by
        funext i j
        exact smul_add _ _ _
      simp only [ℓ, he, (hlin _).map_add, Finset.sum_add_distrib]
    · have he : (fun i j ↦ ξ j • (c • ψ) i) = c • fun i j ↦ ξ j • ψ i := by
        funext i j
        simp only [Pi.smul_apply, smul_comm (ξ j) c]
      simp only [ℓ, he, (hlin _).map_smul, Finset.smul_sum]
  change sobolevNegNorm (γ / 2) (fun Φ ↦ ℓ (fun i ↦ ∑ a, ξ a • Φ i a)) = ⊤
  rw [sgdual_vecMulVec_eq_top_iff _ ℓ (fun c ψ ↦ (hℓ.map_smul c ψ).trans (smul_eq_mul _ _)) hξ j₀]
  by_contra hfin
  apply hfail
  let V : TopologicalSpace.Opens (Vec d) := ⟨cube 0 (-2), (cube_isDomain 0 (-2)).1⟩
  refine sglift_memLocalSobolev (half_pos hγ) (j := fun _ ↦ j₀) ?_ hfin V ?_
    ((hcont ξ).aestronglyMeasurable.restrict) ?_
  · exact ⟨fun _ _ ↦ hℓ.map_add _ _, fun _ _ ↦ hℓ.map_smul _ _⟩
  · obtain ⟨C, hC⟩ := (cube_isDomain (0 : Vec d) (-2)).2.1.isCompact_closure.exists_bound_of_continuousOn
        (hcont ξ).continuousOn
    exact ⟨C, fun y hy ↦ by simpa using hC y (subset_closure hy)⟩
  · intro i φ hφ
    have he : (fun a b ↦ ξ b • (Pi.single i (Pi.single j₀ φ) : CnTest d) a j₀) =
        ∑ k : Fin d, ξ k • (Pi.single i (Pi.single k φ) : CnTest d) := by
      funext a b
      by_cases ha : a = i
      · subst a
        simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
          smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · simp [Pi.single_eq_of_ne ha, Finset.sum_apply]
    have hmap (k : Fin d) : T k (∑ a : Fin d, ξ a • (Pi.single i (Pi.single a φ) : CnTest d)) =
        -(ξ k * ∫ x : EuclideanSpace ℝ (Fin d), inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) *
          fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1)) := by
      let F : CnTest d →ₗ[ℝ] ℝ := IsLinearMap.mk' (T k) (hlin k)
      change F _ = _
      rw [map_sum, Finset.sum_eq_single k]
      · change T k (ξ k • _) = _
        rw [(hlin k).map_smul, hgrad k i k φ hφ, Pi.single_eq_same]
        simp only [one_mul, smul_eq_mul, mul_neg]
      · intro a _ ha
        change T k (ξ a • _) = 0
        rw [(hlin k).map_smul, hgrad k i a φ hφ, Pi.single_eq_of_ne ha]
        simp only [zero_mul, neg_zero, smul_zero]
      · simp
    have hint (k : Fin d) : Integrable fun x : EuclideanSpace ℝ (Fin d) ↦
        inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) *
        fderiv ℝ (fun y ↦ φ y) x (EuclideanSpace.single i 1) := by
      have hcu := (hcont (Pi.single k 1)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous
      exact (hcu.mul (cnid_fderiv_cont φ i).1).integrable_of_hasCompactSupport
        (cnid_fderiv_cont φ i).2.mul_left
    change (∑ k, T k (fun a b ↦ ξ b • (Pi.single i (Pi.single j₀ φ) : CnTest d) a j₀)) = _
    simp only [he, hmap, Finset.sum_neg_distrib, hcomb ξ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun k _ ↦ (hint k).const_mul _)]
    simp only [integral_const_mul]

/-- Theorem 3.7, last sentence: under (AN) or a positive Gaussian component, all unit
directions fail endpoint negative-Sobolev regularity on a single full-measure event. The rank-one matrix readout is (T ξ) ξᵀ. -/
theorem qininthW_not_mem_of_an_or_gaussian (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (HasPropertyAN M ∨ ∃ cG : ℝ, 0 < cG ∧ HasGaussianComponent M γ cG) →
      ∃ h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G,
      Germ.LiftPred (fun T : CnTest d → ℝ ↦ ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        MatrixChaos.sobolevNegNorm (γ / 2)
          (fun Φ ↦ T (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤) (centralNinthLimit M γ h) := by
  let : NeZero d := ⟨by omega⟩
  classical
  obtain ⟨γL, hγL, hL⟩ := cnlim_isLimit d hd cstar hcstar
  obtain ⟨γG, hγG, hG⟩ := cnid_grad d hd cstar hcstar
  obtain ⟨γI, hγI, hI⟩ := cnid_selection d hd cstar hcstar
  obtain ⟨γN, hγN, hN⟩ := Flat.qinoflat_ae_unit_open_of_an_or_gaussian d hd cstar hcstar
  obtain ⟨γS, hγS, hS⟩ := inviscidSolution_sobolev d hd cstar hcstar
  refine ⟨min γL (min γG (min γI (min γN γS))),
    lt_min hγL (lt_min hγG (lt_min hγI (lt_min hγN hγS))), ?_⟩
  intro γ hγ hle M hM hrot hlaw
  simp only [le_min_iff] at hle
  choose T hT using fun k : Fin d ↦ hL γ hγ hle.1 M hM hrot (Pi.single k 1) (basis_unit k)
  let U : (ℤ → ShellField d) → CnTest d → ℝ := fun ω Φ ↦ ∑ k, T k ω Φ
  have hU : IsCentralNinthLimit M γ U := matrix_limit_of_basis T hT
  have h := matrix_limit_germ hU
  have he := (centralNinthLimit_spec M γ h (U : Germ (ae M.P.toMeasure) (CnTest d → ℝ))).1
    ⟨U, hU, rfl⟩
  refine ⟨h, ?_⟩
  rw [← he, Germ.liftPred_coe]
  let s := γ / 2 + 1
  have hs : γ / 2 < s := lt_add_of_pos_right _ zero_lt_one
  have hTk k := hT k s hs 1 le_rfl
  -- Intersect only the basis events before introducing the arbitrary slope.
  have hae := ae_all_iff.2 fun k : Fin d ↦
    hG γ hγ hle.2.1 M hM hrot (Pi.single k 1) (T k) s 1 zero_lt_one (hTk k)
  filter_upwards [hae, hI γ hγ hle.2.2.1 M hM hrot, hN γ hγ hle.2.2.2.1 M hM hrot hlaw,
    hS γ hγ hle.2.2.2.2 M hM hrot] with ω hg hi hn hs'
  intro ξ hξ
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at hξ
  have hD := cube_isDomain (0 : Vec d) (-2)
  have hconn := (isOpenBoundedConvexDomain_cube_zero (d := d) (-2)).convex.isConnected hD.2.2
  exact endpoint_of_columns hγ ω (fun k ↦ T k ω) (fun k ↦ (hTk k).1 ω) hg
    (fun ξ ↦ (hi.1 ξ).1) hi.2 ξ hξ0
    ((hs' 0 ξ).2 ⟨_, hD.1⟩ ivcells_cube_two_subset hconn
      (hn ξ hξ0 _ hD.1 hD.2.2 ivcells_cube_two_subset))

/-- The central-ninth endpoint for laws with (AN). -/
theorem qininthW_not_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∃ h : ∃! G : Germ (ae M.P.toMeasure) (CnTest d → ℝ),
        ∃ T, IsCentralNinthLimit M γ T ∧ (T : Germ (ae M.P.toMeasure) (CnTest d → ℝ)) = G,
      Germ.LiftPred (fun T : CnTest d → ℝ ↦ ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        MatrixChaos.sobolevNegNorm (γ / 2)
          (fun Φ ↦ T (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤) (centralNinthLimit M γ h) := by
  obtain ⟨γA, hγA, H⟩ := qininthW_not_mem_of_an_or_gaussian d hd cstar hcstar
  exact ⟨γA, hγA, fun γ hγ hsmall M hM hrot hAN ↦ H γ hγ hsmall M hM hrot (Or.inl hAN)⟩

end

end QuenchedIntermittency
