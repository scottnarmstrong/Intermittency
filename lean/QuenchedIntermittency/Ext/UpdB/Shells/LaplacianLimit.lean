module

public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
import QuenchedIntermittency.Ext.UpdB.Shells.ClosedBounds
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianJets
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianRegularity
import QuenchedIntermittency.Ext.UpdB.Shells.WeakPotentials
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import AnomalousScaling.Exports.ShellPolish

/-! # Closedness of the Laplacian and divergence-form classes

Step A1 of `sections/13-bshells.tex`. The classical jet converges locally uniformly. The third
derivatives converge in compactly supported test pairings and retain the remaining share of the
common potential bound.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal

namespace QuenchedIntermittency

private theorem shellPotential_weak_limit_of_bounds {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (G : ℕ → Vec d → E) (b : ℕ → ℝ) {B : ℝ} (hb : ∀ n, 0 ≤ b n)
    (hB : 0 ≤ B) (hlim : Tendsto b atTop (𝓝 B))
    (hG : ∀ n, AEStronglyMeasurable (G n) volume)
    (hGb : ∀ n, ∀ᵐ x ∂volume, ‖G n x‖ ≤ b n) :
    ∃ (g : Vec d → E) (τ : ℕ → ℕ), StrictMono τ ∧
      AEStronglyMeasurable g volume ∧ (∀ᵐ x ∂volume, ‖g x‖ ≤ B) ∧
      ∀ ψ : Vec d → E, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun n ↦ ∫ x, inner ℝ (ψ x) (G (τ n) x)) atTop (𝓝 (∫ x, inner ℝ (ψ x) (g x))) := by
  let T (n : ℕ) (x : Vec d) := (b n)⁻¹ • G n x
  have hT (n : ℕ) : AEStronglyMeasurable (T n) volume := (hG n).const_smul _
  have hTb (n : ℕ) : ∀ᵐ x ∂volume, ‖T n x‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    filter_upwards [hGb n] with x hx
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hb n))]
    apply (mul_le_mul_of_nonneg_left hx (inv_nonneg.2 (hb n))).trans
    rcases (hb n).eq_or_lt with hn | hn
    · simp [← hn]
    · rw [inv_mul_cancel₀ hn.ne']
      exact le_rfl
  obtain ⟨u, τ, hτ, hu, hub, htest⟩ := exists_shellPotential_weak_subseq T 1 hT hTb
  refine ⟨fun x ↦ B • u x, τ, hτ, hu.const_smul B, ?_, ?_⟩
  · filter_upwards [hub] with x hx
    rw [norm_smul, Real.norm_of_nonneg hB]
    simpa only [NNReal.coe_one, mul_one] using mul_le_mul_of_nonneg_left hx hB
  · intro ψ hψ hψc
    have hgT (n : ℕ) : G n =ᵐ[volume] fun x ↦ b n • T n x := by
      filter_upwards [hGb n] with x hx
      by_cases hn : b n = 0
      · simpa only [hn, zero_smul, ← norm_le_zero_iff] using hx
      · exact (smul_inv_smul₀ hn (G n x)).symm
    have h := (hlim.comp hτ.tendsto_atTop).mul (htest ψ hψ hψc)
    simp_rw [real_inner_smul_right, integral_const_mul]
    refine h.congr fun n ↦ ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hgT (τ n)] with x hx
    simpa only [real_inner_smul_right, Function.comp_apply] using (congrArg (inner ℝ (ψ x)) hx).symm

/-- The Euclidean norm of an array bounds each of its components. -/
theorem laplacianArray_entry_le {d k : ℕ} (u : (Fin k → Fin d) → Fin d → Fin d → ℝ)
    (i : Fin k → Fin d) (a b : Fin d) :
    |u i a b| ≤ Real.sqrt (∑ j, ∑ p, ∑ q, u j p q ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun q ↦ u i a q ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans
    ((Finset.single_le_sum (f := fun p ↦ ∑ q, u i p q ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun j ↦ ∑ p, ∑ q, u j p q ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))

private theorem laplacianIntegral_tendsto {d : ℕ} {a : ℕ → Vec d → ℝ} {a₀ t : Vec d → ℝ}
    {M : ℝ} (ha : ∀ n, Continuous (a n)) (hM : ∀ n x, |a n x| ≤ M)
    (ht : Continuous t) (htc : HasCompactSupport t)
    (hlim : ∀ x, Tendsto (fun n ↦ a n x) atTop (𝓝 (a₀ x))) :
    Tendsto (fun n ↦ ∫ x, a n x * t x) atTop (𝓝 (∫ x, a₀ x * t x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ M * |t x|)
    (fun n ↦ ((ha n).mul ht).aestronglyMeasurable)
    ((ht.abs.integrable_of_hasCompactSupport htc.abs).const_mul _) ?_ ?_
  · intro n
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM n x) (abs_nonneg _)
  · exact ae_of_all _ fun x ↦ (hlim x).mul_const (t x)

private theorem laplacianBudget_le_of_tendsto {X : Type*} [Nonempty X]
    (F : ℕ → ℕ → X → ℝ≥0∞) (f : ℕ → X → ℝ≥0∞) (R : ℕ → ℝ≥0∞) (B M : ℝ≥0∞)
    (hF : ∀ k ≤ 2, ∀ x, Tendsto (fun n ↦ F n k x) atTop (𝓝 (f k x)))
    (hR : Tendsto R atTop (𝓝 B))
    (hM : ∀ n, (⨆ x, F n 0 x) + (⨆ x, F n 1 x) + (⨆ x, F n 2 x) + R n ≤ M) :
    (⨆ x, f 0 x) + (⨆ x, f 1 x) + (⨆ x, f 2 x) + B ≤ M := by
  simp only [ENNReal.iSup_add, ENNReal.add_iSup]
  refine iSup_le fun x₂ ↦ iSup_le fun x₁ ↦ iSup_le fun x₀ ↦ ?_
  refine le_of_tendsto ((((hF 0 (by omega) x₀).add (hF 1 (by omega) x₁)).add
    (hF 2 (by omega) x₂)).add hR) (Eventually.of_forall fun n ↦ ?_)
  exact (add_le_add (add_le_add (add_le_add (le_iSup (F n 0) x₀) (le_iSup (F n 1) x₁))
    (le_iSup (F n 2) x₂)) le_rfl).trans (hM n)

private noncomputable def laplacianJetNorm {d : ℕ} (u : Vec d → Mat d) (k : ℕ) (x : Vec d) : ℝ :=
  Real.sqrt (∑ i : Fin k → Fin d, ∑ a : Fin d, ∑ b : Fin d,
    (iteratedFDeriv ℝ k (fun y ↦ u y a b) x (fun l ↦ (Pi.single (i l) 1 : Vec d))) ^ 2)

private theorem laplacianJet_norm_tendsto {d k : ℕ} {m : ℕ → Vec d → Mat d} {u : Vec d → Mat d}
    {x : Vec d} (h : ∀ a b, Tendsto (fun n ↦ iteratedFDeriv ℝ k (fun y ↦ m n y a b) x)
      atTop (𝓝 (iteratedFDeriv ℝ k (fun y ↦ u y a b) x))) :
    Tendsto (fun n ↦ ENNReal.ofReal (laplacianJetNorm (m n) k x)) atTop
      (𝓝 (ENNReal.ofReal (laplacianJetNorm u k x))) := by
  apply (ENNReal.continuous_ofReal.tendsto _).comp
  apply Tendsto.sqrt
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun a _ ↦
    tendsto_finsetSum _ fun b _ ↦ ?_
  exact (((ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.tendsto _).comp (h a b)).pow 2

/-- Step A1 of the proofs of Theorems 3.22 and 3.23 (`13-bshells.tex:12–17`), first claim: for every
`M′ > 0`, the classes `𝓛_{M′}` (bounded Laplacian shell fields) and `𝓓_{M′}` (bounded
divergence-form shell fields) are closed in the space `𝒥` of shell fields (`ShellField d` with its
topology). (The second claim, the scaled potentials (e.bsA.pot) of every shell, follows by scaling;
it needs no measurable choice of the potentials.) -/
theorem isClosed_laplacianShell_divFormShell (d : ℕ) (M' : ℝ) (_hM' : 0 < M') :
    IsClosed {j : ShellField d | IsLaplacianShell j M'} ∧
      IsClosed {j : ShellField d | IsDivFormShell j M'} := by
  classical
  refine ⟨isSeqClosed_iff_isClosed.mp ?_, isClosed_divFormShell d _hM'.le⟩
  intro j j₀ hj hj₀
  have hshell : IsBoundedShell j₀ M' :=
    (isClosed_boundedShell d M').isSeqClosed (fun n ↦ (hj n).1) hj₀
  choose m hm hΔ g hg hweak hbudget using fun n ↦ (hj n).2
  let deriv (n k : ℕ) (x : Vec d) (i : Fin k → Fin d) (a b : Fin d) :=
    iteratedFDeriv ℝ k (fun y ↦ m n y a b) x (fun l ↦ (Pi.single (i l) 1 : Vec d))
  let N (n k : ℕ) (x : Vec d) := Real.sqrt (∑ i, ∑ a, ∑ b, deriv n k x i a b ^ 2)
  let A (n k : ℕ) := ⨆ x, ENNReal.ofReal (N n k x)
  let I := (Fin 3 → Fin d) × Fin d × Fin d
  let E := EuclideanSpace ℝ I
  let G (n : ℕ) (x : Vec d) : E := WithLp.toLp 2 fun i : I ↦ g n x i.1 i.2.1 i.2.2
  have hnorm (v : E) : ‖v‖ = Real.sqrt (∑ i : Fin 3 → Fin d, ∑ a : Fin d, ∑ b : Fin d,
      (v (i, a, b)) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  let R (n : ℕ) := eLpNorm (fun x ↦ ‖G n x‖) ⊤ volume
  have hbudget' (n : ℕ) : A n 0 + A n 1 + A n 2 + R n ≤ ENNReal.ofReal M' := by
    simpa only [A, N, deriv, R, hnorm] using hbudget n
  have hR (n : ℕ) : R n ≤ ENNReal.ofReal M' :=
    (le_add_of_nonneg_left bot_le).trans (hbudget' n)
  let b (n : ℕ) := (R n).toReal
  have hb (n : ℕ) : 0 ≤ b n := ENNReal.toReal_nonneg
  have hbM (n : ℕ) : b n ≤ M' := ENNReal.toReal_le_of_le_ofReal _hM'.le (hR n)
  have hG (n : ℕ) : AEStronglyMeasurable (G n) volume :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : I ↦
      (continuous_apply_apply i.2.1 i.2.2).comp (continuous_apply i.1))).comp_aestronglyMeasurable (hg n)
  have hGb (n : ℕ) : ∀ᵐ x ∂volume, ‖G n x‖ ≤ b n := by
    have he := ae_le_eLpNormEssSup (μ := volume) (f := fun x ↦ ‖G n x‖)
    rw [← eLpNorm_exponent_top (hG n).norm] at he
    filter_upwards [he] with x hx
    rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (hb n)).mp (by
      rwa [ENNReal.ofReal_toReal ((hR n).trans_lt ENNReal.ofReal_lt_top).ne])
  have hN (n k : ℕ) (hk : k ≤ 2) (x : Vec d) : N n k x ≤ M' := by
    apply (ENNReal.ofReal_le_ofReal_iff _hM'.le).mp
    apply (le_iSup (fun x ↦ ENNReal.ofReal (N n k x)) x).trans
    refine le_trans ?_ (hbudget' n)
    interval_cases k
    · exact (le_add_of_nonneg_right bot_le).trans
        ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    · exact (le_add_of_nonneg_left bot_le).trans
        ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
    · exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
  have hcoord (n k : ℕ) (hk : k ≤ 2) (i : Fin k → Fin d) (a b : Fin d) (x : Vec d) :
      |deriv n k x i a b| ≤ M' :=
    (laplacianArray_entry_le (deriv n k x) i a b).trans (hN n k hk x)
  have hLip (n : ℕ) (i : Fin 2 → Fin d) (a b : Fin d) :
      LipschitzWith ((d : ℝ) * M').toNNReal (fun x ↦ deriv n 2 x i a b) := by
    let idx (c : Fin d) : Fin 3 → Fin d := Fin.cons c i
    have hi (c : Fin d) :
        (fun l ↦ (Pi.single (i l) 1 : Vec d)) =
          ![(Pi.single (idx c 1) 1 : Vec d), Pi.single (idx c 2) 1] := by
      ext l
      fin_cases l <;> rfl
    refine shellPotential_lipschitzWith_of_weakPartials _hM'.le ?_
      (hcoord n 2 le_rfl i a b) (g := fun c x ↦ g n x (idx c) a b) ?_ ?_ ?_
    · let P := ContinuousMultilinearMap.apply ℝ _ ℝ (fun l : Fin 2 ↦ (Pi.single (i l) 1 : Vec d))
      exact P.continuous.comp ((hm n a b).continuous_iteratedFDeriv (m := 2) (by norm_num))
    · intro c
      let e : ((Fin 3 → Fin d) → Mat d) → ℝ := fun V ↦ V (idx c) a b
      have he : Continuous e := (continuous_apply_apply a b).comp (continuous_apply (idx c))
      exact he.comp_aestronglyMeasurable (hg n)
    · intro c
      filter_upwards [hGb n] with x hx
      exact (laplacianArray_entry_le (fun i a b ↦ G n x (i, a, b)) (idx c) a b).trans
        ((hnorm _).ge.trans (hx.trans (hbM n)))
    · intro φ hφ hc c
      simpa only [deriv, hi c, idx, Fin.cons_zero] using hweak n φ hφ hc (idx c) a b
  obtain ⟨B, hBI, σ, hσ, hB⟩ := isCompact_Icc.tendsto_subseq
    (x := b) (fun n ↦ show b n ∈ Set.Icc 0 M' from ⟨hb n, hbM n⟩)
  obtain ⟨u, τ, hτ, hu, hjet⟩ := exists_shellPotential_jet_subseq
    (m ∘ σ) (fun n ↦ hm (σ n)) M' _hM'.le (fun n ↦ hcoord (σ n)) _
    (fun n ↦ hLip (σ n))
  obtain ⟨W, ρ, hρ, hW, hWb, htest⟩ := shellPotential_weak_limit_of_bounds
    (G ∘ σ ∘ τ) (b ∘ σ ∘ τ) (fun n ↦ hb _) hBI.1 (hB.comp hτ.tendsto_atTop)
    (fun n ↦ hG _) (fun n ↦ hGb _)
  let S := σ ∘ τ ∘ ρ
  have hS : Tendsto S atTop atTop := ((hσ.comp hτ).comp hρ).tendsto_atTop
  have hlim (k : ℕ) (hk : k ≤ 2) (a b : Fin d) (x : Vec d) :
      Tendsto (fun n ↦ iteratedFDeriv ℝ k (fun y ↦ m (S n) y a b) x) atTop
        (𝓝 (iteratedFDeriv ℝ k (fun y ↦ u y a b) x)) :=
    (hjet k hk a b x).comp hρ.tendsto_atTop
  let w (x : Vec d) (i : Fin 3 → Fin d) (a b : Fin d) : ℝ := W x (i, a, b)
  refine ⟨hshell, u, hu, ?_, w, ?_, ?_, ?_⟩
  · intro x a b
    have hl := (((continuous_apply_apply a b).comp (ShellField.continuous_eval x)).tendsto j₀).comp
      (hj₀.comp hS)
    have hr := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      ((ContinuousMultilinearMap.apply ℝ _ ℝ
        ![(Pi.single i 1 : Vec d), Pi.single i 1]).continuous.tendsto _).comp
          (hlim 2 le_rfl a b x)
    exact tendsto_nhds_unique hl (hr.congr fun n ↦ (hΔ (S n) x a b).symm)
  · exact (continuous_pi fun i ↦ continuous_matrix fun a b ↦
      (EuclideanSpace.proj ((i, a, b) : I)).continuous).comp_aestronglyMeasurable hW
  · intro φ hφ hc i a b
    let v : Fin 2 → Vec d := ![Pi.single (i 1) 1, Pi.single (i 2) 1]
    let t (x : Vec d) := fderiv ℝ φ x (Pi.single (i 0) 1)
    have ht : Continuous t := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have htc : HasCompactSupport t := hc.fderiv_apply ℝ _
    have hv (l : Fin 2) : v l = Pi.single (i (Fin.succ l)) 1 := by fin_cases l <;> rfl
    let D := ContinuousMultilinearMap.apply ℝ _ ℝ v
    have hdb (n : ℕ) (x : Vec d) : |D (iteratedFDeriv ℝ 2 (fun y ↦ m (S n) y a b) x)| ≤ M' := by
      have he : v = fun l ↦ (Pi.single (i (Fin.succ l)) 1 : Vec d) := funext hv
      change |iteratedFDeriv ℝ 2 (fun y ↦ m (S n) y a b) x v| ≤ _
      rw [he]
      exact hcoord (S n) 2 le_rfl (fun l ↦ i (Fin.succ l)) a b x
    have hleft := laplacianIntegral_tendsto
      (fun n ↦ D.continuous.comp ((hm (S n) a b).continuous_iteratedFDeriv (m := 2) (by norm_num)))
      hdb ht htc (fun x ↦ (D.continuous.tendsto _).comp (hlim 2 le_rfl a b x))
    let e : E := EuclideanSpace.single (i, a, b) 1
    have he (z : E) : inner ℝ e z = z (i, a, b) := by
      dsimp only [e]
      rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
    have hright := htest (fun x ↦ φ x • e) (hφ.continuous.smul continuous_const) hc.smul_right
    simp only [real_inner_smul_left, he] at hright
    have hr : Tendsto (fun n ↦ -∫ x, g (S n) x i a b * φ x) atTop
        (𝓝 (-∫ x, w x i a b * φ x)) := by
      simpa only [S, Function.comp_apply, G, w, mul_comm] using hright.neg
    exact tendsto_nhds_unique hleft (hr.congr fun n ↦ (hweak (S n) φ hφ hc i a b).symm)
  · have hlast : eLpNorm (fun x ↦ ‖W x‖) ⊤ volume ≤ ENNReal.ofReal B := by
      rw [eLpNorm_exponent_top hW.norm]
      exact eLpNormEssSup_le_of_ae_bound
        (hWb.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
    rw [show (fun x ↦ Real.sqrt (∑ i, ∑ a, ∑ b, w x i a b ^ 2)) = (fun x ↦ ‖W x‖) from
      funext fun x ↦ (hnorm (W x)).symm]
    refine (add_le_add_right hlast _).trans ?_
    have hb' : Tendsto (fun n ↦ R (S n)) atTop (𝓝 (ENNReal.ofReal B)) := by
      refine ((ENNReal.continuous_ofReal.tendsto B).comp
        (hB.comp (hτ.tendsto_atTop.comp hρ.tendsto_atTop))).congr fun n ↦ ?_
      exact ENNReal.ofReal_toReal ((hR (S n)).trans_lt ENNReal.ofReal_lt_top).ne
    exact laplacianBudget_le_of_tendsto (fun n k x ↦ ENNReal.ofReal (N (S n) k x))
      (fun k x ↦ ENNReal.ofReal (laplacianJetNorm u k x)) _ _ _
      (fun k hk x ↦ laplacianJet_norm_tendsto (m := m ∘ S) (fun a b ↦ hlim k hk a b x)) hb'
      (fun n ↦ hbudget' (S n))

end QuenchedIntermittency
