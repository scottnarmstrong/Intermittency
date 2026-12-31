module

public import AnomalousScaling.Ext.Increment.Recurrence.RemainderReadout
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Frozen.residueScale_step
public import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Ext.Increment.First
import AnomalousScaling.Ext.Increment.Recurrence.Bounded
import AnomalousScaling.Ext.Increment.Recurrence.ChainMain
import AnomalousScaling.Ext.Increment.Recurrence.DecouplingWeights
import AnomalousScaling.Ext.Increment.Recurrence.Observations
import AnomalousScaling.Ext.Increment.Recurrence.ObservedRecurrence
import AnomalousScaling.Ext.Increment.Recurrence.SecondRemainder
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.SecondOrder.Slopes.Sigma
import AnomalousScaling.Weighted.Sigma.Independence

/-!
# The recurrence for the increments

AZ, Proposition 14.18 (`sections/14-increments.tex:240-275`): the assembly of Step 3 from the
first-scale bounds, the two remainder estimates and the decoupling estimate.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm matrixOperatorNorm vecNorm_nonneg)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ} {n L' L m : ℤ} {r : ℝ} {e' : Vec d}

/-- The parent moments are `𝒟(m)`, summed over the pairs. -/
private theorem parent_moment_eq (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ϑ : cube (0 : Vec d) 0) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    (he' : vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p) :
    incrementCellStructure M n r hr ϑ e' he' p hp ⟨m, hs.1.trans (hs.2.1.trans hs.2.2)⟩ =
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        vecNorm (incrementParent M hs i y ϑ hr he' ω) ^ p) ∂M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  rw [increment_parent_moment M hs ϑ hp]
  refine lintegral_congr fun ω ↦ congrArg (ENNReal.ofReal ∘ pairCellAvg) (funext fun i ↦
    funext fun y ↦ ?_)
  have key : ∀ {w w' : Fin d → ℤ} (_ : w = w') (hw : w - 0 ∈ cellIndex d n (m - 2))
      (hw' : w' - 0 ∈ cellIndex d n (m - 2)),
      incrementVector M.nu_pos n m (hs.1.trans (hs.2.1.trans hs.2.2)) 0 w hw ϑ r hr e' he' ω =
        incrementVector M.nu_pos n m (hs.1.trans (hs.2.1.trans hs.2.2)) 0 w' hw' ϑ r hr e' he' ω :=
      by
    rintro w _ rfl _ _
    rfl
  exact congrArg (vecNorm · ^ p) (key (Proof.pairCellEquiv_apply_val hs ⟨i, y⟩) _ _)

/-- **AZ Proposition 14.18**: the recurrence for the structure function `𝒟` of the increments, for
every shift `ϑ`. It is
the instance of Lemma 14.12 for the increment vectors, which are observed by Lemma 14.17(b); the
mixed moments of `𝐫^v` and of the coarse slope are Theorem 3.14(a) for the increments. -/
theorem inc_recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → ∀ hJ₀ : J₀ = j + J + 1,
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    ∀ (e e' : Vec d), vecNorm e = 1 → ∀ he' : vecNorm e' = 1,
    ∀ ϑ : cube (0 : Vec d) 0,
    let D := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ∀ (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (hb : J₀ ≤ b),
    let x := fun a : ℕ ↦
      D ⟨residueScale n (blockLength κ M.gamma) res a, residueScale_ge_base n _ res a⟩
    AlmostMonotone M n e e' p κ res 2 (b - 1) →
    (∀ a a' : ℕ, a ≤ a' → a' ≤ b - 1 →
      0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧
        D ⟨n + 2, le_rfl⟩ ≤ ENNReal.ofReal 2 * x a') →
    let hs := residueScale_step (n := n) res (j := j) (b := b) (by omega)
    let DL := D ⟨residueScale n (blockLength κ M.gamma) res (b - 1), hs.1.trans hs.2.1⟩
    let DL' := D ⟨residueScale n (blockLength κ M.gamma) res (b - 1 - j), hs.1⟩
    x b < ⊤ ∧
    |(x b).toReal -
        Real.exp (growthExponent d p * tau M.nu γ cstar
          (residueScale n (blockLength κ M.gamma) res (b - 1)) (blockLength κ γ).toNat) *
          DL.toReal - p * meanSlope M hs * DL'.toReal| ≤ C * p ^ 2 * γ * DL.toReal := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨J1, H1⟩ := inc_first d hd cstar hcstar κ hκ
  obtain ⟨Jv, HV⟩ := exists_increment_remV_le d hd cstar hcstar κ hκ
  obtain ⟨Jr, HR⟩ := recurrence_of_observed d hd cstar hcstar κ hκ
  refine ⟨max 1 (max J1 (max Jv Jr)), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJone, hJ1, hJv, hJr⟩ := hJ
  obtain ⟨_, c1, -, hc1, -, H1⟩ := H1 J j J₀ hJ1 hj hJ₀
  obtain ⟨Cv, cv, hCv, hcv, -, HV⟩ := HV J j J₀ hJv hj hJ₀
  obtain ⟨Cw, cw, hCw, hcw, HW⟩ := exists_increment_remW_le d hd hcstar hκ (j + J + 1)
    (j + 3 * J + 3) (by omega)
  have hN : 1 ≤ j + 3 * J + 3 := Nat.le_add_left 1 _
  obtain ⟨cr, hcr, hcr1, HR⟩ :=
    (incrementWeights_childMoments hd hcstar hκ).exists_of_eventually hd hcstar.1 hN
      (((incrementWeights_rootMoments hd hcstar hκ).eventually cstar hN).mp
        ((HR J j J₀ hJr hj hJ₀).mono fun _ H ↦ H Unit _))
  obtain ⟨C, hC, HR⟩ := HR () _ (hCv.trans (le_max_left Cv Cw))
  refine ⟨C, min cr (min c1 (min cv cw)), hC, lt_min hcr (lt_min hc1 (lt_min hcv hcw.1)),
    (min_le_left _ _).trans hcr1, fun c hc hcc ↦ ?_⟩
  simp only [le_min_iff] at hcc
  obtain ⟨hcr', hc1', hcv', hcw'⟩ := hcc
  obtain ⟨gr, hgr, hgrmax, HR⟩ := HR c hc hcr'
  obtain ⟨g1, hg1, -, H1⟩ := H1 c hc hc1'
  obtain ⟨gv, hgv, -, HV⟩ := HV c hc hcv'
  obtain ⟨gw, hgw, HW⟩ := HW c ⟨hc, hcw'⟩
  refine ⟨min gr (min g1 (min gv gw)), lt_min hgr (lt_min hg1 (lt_min hgv hgw.1)),
    (min_le_left _ _).trans hgrmax, ?_⟩
  intro γ p hp M hM hrot r n hr e e' he he'
  have hγle := hp.2.1
  simp only [le_min_iff] at hγle
  obtain ⟨hγr, hγ1, hγv, hγw⟩ := hγle
  have hγ := hp.1
  have hp2 : 2 ≤ p := hp.2.2.1
  have hp0 : 0 ≤ p := zero_le_two.trans hp2
  intro ϑ
  have h1 := H1 γ p ⟨hγ, hγ1, hp.2.2⟩ M hM hrot r n hr e e' he he' ϑ
  have hv := HV γ p ⟨hγ, hγv, hp.2.2⟩ M hM hrot r n hr e e' he he' ϑ
  intro D res b hb x hAM hmono hs DL DL'
  have hbl : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by have := res.2; omega)
  have hbpos : 0 < (blockLength κ M.gamma).toNat := Nat.zero_lt_of_lt res.2
  set L' := residueScale n (blockLength κ M.gamma) res (b - 1 - j) with hL'
  set L := residueScale n (blockLength κ M.gamma) res (b - 1) with hL
  set m := residueScale n (blockLength κ M.gamma) res b with hm
  have hsc : TwoLevel.IsTwoScales n (blockLength κ M.gamma).toNat (j + J + 1) (j + 3 * J + 3) 0
      L' L m := SecondOrder.so_isTwoScales hbpos (by omega)
    (by rw [hbl, hL, hL']; unfold residueScale; ring)
    (by rw [hbl, hL, hm]; unfold residueScale; ring) hs.1
  have hL'b : L' = residueScale n (blockLength κ M.gamma) res ((b - 1 - j : ℕ) : ℤ) :=
    congrArg (residueScale n (blockLength κ M.gamma) res) (by omega)
  have hx' : x (b - 1 - j) = DL' := congrArg D (Subtype.ext hL'b.symm)
  have hx1 : x (b - 1) = DL := congrArg D (Subtype.ext
    (congrArg (residueScale n (blockLength κ M.gamma) res) (by omega : ((b - 1 : ℕ) : ℤ) = b - 1)))
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hle (a : ℕ) (ha : a ≤ b - 1 - j) := hmono a (b - 1 - j) ha (by omega)
  simp only [hx', h2] at hle
  have hWr := HW ⟨hγ, hγw, hp.2.2⟩ M hM hrot n res ϑ hr he' h1.1.2.2.2 L' L m hsc (b - 1 - j)
    hL'b (hle _ le_rfl).2.2.2 fun a ha ↦ (hle a ha).2.2.1
  have htop (l) : D l < ⊤ := incrementCellStructure_lt_top hd M n hr ϑ he' hp2 l
  have hSS := (hmono (b - 1 - j) (b - 1) (by omega) le_rfl).2.2.1
  rw [hx', hx1, h2] at hSS
  have hchild := increment_child_moments (hr := hr) (he' := he') hd M hrot hs ϑ hp2 (htop _)
  have hstat (i i' : pairIndex d n L' L m) (T : Mat d) := by
    have hF : Measurable fun v : Vec d ↦ matInner (Proof.recurrenceTest p v 1) T := by
      have hI : Continuous (fun Q : Mat d ↦ matInner Q T) := by
        unfold matInner matTranspose Matrix.trace Matrix.diag
        simp only [Matrix.transpose_apply, Matrix.mul_apply]
        fun_prop
      exact (hI.comp ((Proof.continuous_recurrenceTest hp2).comp
        (continuous_id.prodMk (continuous_const (y := (1 : Mat d)))))).measurable
    exact (incrementGrand_expected_cellAvg (hr := hr) (he' := he') hd M hrot hs.1 i ϑ hF).trans
      (incrementGrand_expected_cellAvg (hr := hr) (he' := he') hd M hrot hs.1 i' ϑ hF).symm
  refine HR γ p ⟨hγ, hγr, hp.2.2⟩ M hM hrot n res b hb m L L' rfl rfl rfl hs
    (hx' ▸ (hle _ le_rfl).1) hSS (htop _) (fun i y ↦ incrementParent M hs i y ϑ hr he')
    (fun i y ↦ incrementChild M hs i y ϑ hr he')
    (fun i y ↦ incrementGrand M hs.1 i y ϑ hr he') (fun i y ↦ incrementRemV M hs i y ϑ hr he')
    (fun i y ↦ incrementRemW M hs i y ϑ hr he')
    (fun i y ω ↦ by dsimp only [incrementRemW]; rw [sub_sub, add_sub_cancel])
    (fun i y ω ↦ (add_sub_cancel _ _).symm)
    (fun i y ↦ incrementVector_aemeasurable hd M (hs.1.trans (hs.2.1.trans hs.2.2)) 0 y.1
      (sub_mem_cellIndex (by omega) (Proof.recurrence_childOffset_mem hs i y)
        (by simpa only [sub_zero] using i.2.1)) ϑ hr he')
    (fun i y ↦ (incrementVector_measurable_sigmaLE (hr := hr) (he' := he') hd M
      (hs.1.trans hs.2.1) i.1.1 y.1 (Proof.recurrence_childOffset_mem hs i y) ϑ).mono
        (Weighted.wtSigmaLE_mono M le_rfl (Set.subset_univ _)) le_rfl)
    (parent_moment_eq M hs ϑ hr he' hp2).symm ?_
    (fun i ↦ increment_isObservedFamily hd M hrot hs.1 i.1 ϑ hr he' hp2 hL'b h1.1.2.2.2
      (hle _ le_rfl).2.2.2 fun a ha ↦ (hle a ha).2.2.1) hstat
    (fun q hq hqp ↦ (hv res b hb hAM hmono q hq hqp).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.sqrt_nonneg _)) (by linarith only [hq]))) le_rfl))
    (hWr.trans (mul_le_mul' ?_ le_rfl))
  · refine (ofReal_integral_eq_lintegral_ofReal (Proof.recurrence_integrable_pairCellAvg hchild.1)
      (ae_of_all _ fun ω ↦ div_nonneg (finsum_nonneg fun i ↦ finsum_nonneg fun y ↦
        Real.rpow_nonneg (vecNorm_nonneg _) p)
        (finsum_nonneg fun i ↦ Nat.cast_nonneg _))).symm.trans ?_
    rw [Proof.recurrence_integral_pairCellAvg_sections hchild.1, hchild.2,
      ENNReal.ofReal_toReal (htop _).ne]
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp0) hγ.le) hp0)

end AnomalousScaling
