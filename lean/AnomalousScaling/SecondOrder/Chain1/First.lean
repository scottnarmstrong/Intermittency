module

public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Ext.Second.Base
public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.SecondOrder.Chain1.Defect
public import AnomalousScaling.Frozen.Defs.pairCellAvg
import AnomalousScaling.SecondOrder.Chain1.CellInterpolation
import AnomalousScaling.SecondOrder.Chain1.Endpoint
import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Chain23.Geometry
import AnomalousScaling.SecondOrder.Chain23.CellMoments
import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Frozen.inner_smallest_scale
public import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Step 1 of the chain estimate

The first term of (e.so.two), AZ sections/11-second-order.tex:205-209.
The conditional input is Theorem 9.2(c).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Almost monotonicity at the lowest scale of the residue zero. -/
theorem so_base_almostMonotone {d : ℕ} (M : ABKModel d) {n : ℤ}
    (e e' : Vec d) (p κ : ℝ) (r : Fin (blockLength κ M.gamma).toNat)
    (hr : (r : ℕ) = 0)
    (hpos : 0 < structureFunction M n e e' p (n + 2))
    (hfin : structureFunction M n e e' p (n + 2) < ⊤) :
    AlmostMonotone M n e e' p κ r 2 0 := by
  intro a b hab hb
  have ha : a = 0 := by omega
  have hb' : b = 0 := by omega
  subst a b
  simp only [hr, Nat.cast_zero, zero_mul, add_zero, ENNReal.ofReal_ofNat]
  exact ⟨hpos, hfin, le_mul_of_one_le_left' (by norm_num), le_mul_of_one_le_left' (by norm_num)⟩

private theorem so_chain_pair_at_top {d : ℕ} {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (y : cellIndex d n (m - 2)) :
    let i := ((Proof.pairCellEquiv hs).symm y).1
    soCentre n L' y.1 = i.1.2 ∧ soCentre n L y.1 = i.1.1 := by
  intro i
  have h := so_chain_grandchild_centres (l := L) ⟨hs.1, hs.2.1, le_rfl⟩ i
    ((Proof.pairCellEquiv hs).symm y).2
  have he := congrArg Subtype.val ((Proof.pairCellEquiv hs).apply_symm_apply y)
  simp only [Proof.pairCellEquiv_apply_val] at he
  rw [he] at h
  exact ⟨h.1, h.2.1⟩

/-- Two cells in the same window lie in the same pair of a coarser partition. -/
theorem so_top_pair_eq_of_same_centre {d : ℕ} {n L' L m k : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : n + 2 ≤ k) (hkL' : k ≤ L')
    (y z : cellIndex d n (m - 2)) (h : soCentre n k y.1 = soCentre n k z.1) :
    ((Proof.pairCellEquiv hs).symm y).1 = ((Proof.pairCellEquiv hs).symm z).1 := by
  have hL' : soCentre n L' y.1 = soCentre n L' z.1 := by
    rw [← soCentre_enclosing hk hkL' y.1, ← soCentre_enclosing hk hkL' z.1, h]
  have hL : soCentre n L y.1 = soCentre n L z.1 := by
    rw [← soCentre_enclosing hs.1 hs.2.1 y.1, ← soCentre_enclosing hs.1 hs.2.1 z.1, hL']
  have hy := so_chain_pair_at_top hs y
  have hz := so_chain_pair_at_top hs z
  exact Subtype.ext (Prod.ext (hy.2.symm.trans (hL.trans hz.2)) (hy.1.symm.trans (hL'.trans hz.1)))

/-- A moment bound with a constant at least one, as a bound of the norm. -/
theorem so_ennreal_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {t : ℝ} (ht : 1 ≤ t) {C : ℝ≥0∞} (hC : 1 ≤ C)
    (h : (∫⁻ ω, X ω ^ t ∂μ) ≤ C) : eLpNorm X (ENNReal.ofReal t) μ ≤ C := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [so_eLpNorm_ofReal hX ht₀]
  exact (ENNReal.rpow_le_rpow h (by positivity)).trans
    ((ENNReal.rpow_le_rpow_of_exponent_le hC
      ((div_le_iff₀ ht₀).2 (by simpa only [one_mul] using ht))).trans_eq (ENNReal.rpow_one _))

private theorem so_chain_moment_coeff {Cw Ce C γ p : ℝ} (hCw : 1 ≤ Cw) (hCe : 1 ≤ Ce)
    (hC : 1 ≤ C) (hw : Cw ≤ C) (he : Ce ≤ C) (hγ : 0 ≤ γ) (hp : 0 ≤ p) :
    ENNReal.ofReal (Cw * p * γ) * ENNReal.ofReal Ce ≤ ENNReal.ofReal (C ^ (3 : ℕ) * p * γ) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Cw * p * γ)]
  apply ENNReal.ofReal_le_ofReal
  have h : Cw * Ce ≤ C ^ (3 : ℕ) :=
    (mul_le_mul hw he (zero_le_one.trans hCe) (zero_le_one.trans hC)).trans
      (by rw [← pow_two, pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hC)
  calc
    _ = (Cw * Ce) * (p * γ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (mul_nonneg hp hγ)).trans_eq (by ring)

/-- A weighted moment averaged over the cells of the parent is the average of the individual
cell integrals over the pairs. -/
private theorem so_parent_moment_sections {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (X B : cellIndex d n (m - 2) → Ω → ℝ)
    (hX : ∀ y, AEMeasurable (X y) μ) (hB : ∀ y, AEMeasurable (B y) μ)
    (hX₀ : ∀ y ω, 0 ≤ X y ω) (hB₀ : ∀ y ω, 0 ≤ B y ω) {p : ℝ} (hp : 0 ≤ p) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (X (Proof.pairCellEquiv hs i) ω) ^ p *
      ENNReal.ofReal (B (Proof.pairCellEquiv hs i) ω) ^ p ∂μ) ∂ν) =
      ∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y ↦ X y ω ^ p * B y ω ^ p)) ∂μ := by
  intro I ν
  simp_rw [← Proof.pairCellAvg_reindex hs]
  rw [so_lintegral_pairCellAvg_sections hs
    (f := fun z ↦ X (Proof.pairCellEquiv hs z.2) z.1 ^ p * B (Proof.pairCellEquiv hs z.2) z.1 ^ p)
    (fun i ↦ ((hX (Proof.pairCellEquiv hs i)).pow_const p).mul
      ((hB (Proof.pairCellEquiv hs i)).pow_const p))
    (fun z ↦ mul_nonneg (Real.rpow_nonneg (hX₀ _ _) _) (Real.rpow_nonneg (hB₀ _ _) _))]
  exact lintegral_congr fun i ↦ lintegral_congr fun ω ↦ by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hX₀ _ _) _), ENNReal.ofReal_rpow_of_nonneg (hX₀ _ _) hp,
      ENNReal.ofReal_rpow_of_nonneg (hB₀ _ _) hp]

/-- **Averaging over windows, on the pairs of the parent partition**: a common bound for the means
of `D^p` over the windows of scale `k₀`, weighted by a factor that is constant on each window. -/
theorem so_weighted_average_of_windows {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {n k₀ k L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (ht : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ m)
    {p : ℝ} (hp : 0 ≤ p) {X : cellIndex d n (m - 2) → Ω → ℝ} {D : (Fin d → ℤ) → Ω → ℝ}
    (hX₀ : ∀ y ω, 0 ≤ X y ω) (hD₀ : ∀ y ω, 0 ≤ D y ω) (hX : ∀ y, AEMeasurable (X y) μ)
    (hD : ∀ y, AEMeasurable (D y) μ)
    (hXc : ∀ y z : cellIndex d n (m - 2), soCentre n k₀ y.1 = soCentre n k₀ z.1 → X y = X z)
    {B : ℝ≥0∞} (hB : ∀ (i : pairIndex d n k₀ k m) (z : cellIndex d n (m - 2)),
      soCentre n k₀ z.1 = i.1.2 → (∫⁻ ω, ENNReal.ofReal (X z ω) ^ p * ENNReal.ofReal
        (cellAvg _ fun y : pairCells d n k₀ i.1 ↦ D y.1 ω ^ p) ∂μ) ≤ B) :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (X (Proof.pairCellEquiv hs i) ω) ^ p *
      ENNReal.ofReal (D i.2.1 ω) ^ p ∂μ) ∂ν) ≤ B := by
  have h := so_parent_moment_sections hs X (fun y ↦ D y.1) hX (fun y ↦ hD y.1) hX₀
    (fun y ↦ hD₀ y.1) hp
  simp only [Proof.pairCellEquiv_apply_val] at h
  exact h.trans_le (so_lintegral_windows_le ht hp hX₀ hD₀ hX hD hXc hB)

/-- The first term of (e.so.two) for vectors `v` of the shells up to `k ≤ L'`: the interpolation
between the mean of the `p`-th powers of `v` and the weighted `p`-th moment of the defect. -/
theorem so_chain_first_of_vectors {d : ℕ} [NeZero d] (M : ABKModel d) {n k L' L m : ℤ}
    (hT : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hkL' : k ≤ L') (top s : ℕ)
    (v D : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d)
    (hv : ∀ y, Measurable[sigmaLE M k Set.univ] (fun ω ↦ ENNReal.ofReal (vecNorm (v y ω))))
    (hD : ∀ y, Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (D y ω))))
    (hU : ∀ i, Measurable[sigmaIoc M L' m] (fun ω ↦ ENNReal.ofReal (soUpsilon M hT i top s ω)))
    {p q γ C : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hγ : 0 ≤ γ) (hpγ : p ^ 2 * γ ≤ 1) (hC : 1 ≤ C)
    (hUp : ∀ i, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i top s ω) ^ p ∂completedLaw M) ≤ ENNReal.ofReal C)
    {S : ℝ≥0∞} :
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (vecNorm (v i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤ S →
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i.1 top s ω) ^ p *
      ENNReal.ofReal (vecNorm (D i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤
        2 * ENNReal.ofReal (C ^ (3 : ℕ) * p * γ) ^ p * S →
    (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
      soUpsilon M hT i top s ω ^ p * vecNorm (v y.1 ω) ^ (p - q) * vecNorm (D y.1 ω) ^ q))
        ∂completedLaw M) ≤
      ENNReal.ofReal (2 * C ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * S := by
  intro I ν hmean hdef
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hp₀ : 0 ≤ p := zero_le_one.trans (hq.trans hqp)
  have hU₀ (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : 0 ≤ soUpsilon M hT i top s ω := by
    unfold soUpsilon
    split <;> positivity
  have hreal {f : (ℤ → ShellField d) → ℝ} (h₀ : ∀ ω, 0 ≤ f ω)
      (hf : Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (f ω))) :
      AEMeasurable f (completedLaw M) :=
    hf.ennreal_toReal.aemeasurable.congr (ae_of_all _ fun ω ↦ ENNReal.toReal_ofReal (h₀ ω))
  have hUm (i : pairIndex d n L' L m) := hreal (hU₀ i)
    ((hU i).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc L' m))) le_rfl)
  have hvm (y : Fin d → ℤ) := hreal (fun ω ↦ vecNorm_nonneg (v y ω))
    ((hv y).mono (sigmaLE_le_completedSigma M k _) le_rfl)
  have hDm (y : Fin d → ℤ) := hreal (fun ω ↦ vecNorm_nonneg (D y ω)) (hD y)
  have hsec {B : (Fin d → ℤ) → (ℤ → ShellField d) → Vec d}
      (hB : ∀ y, AEMeasurable (fun ω ↦ vecNorm (B y ω)) (completedLaw M)) :
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
        soUpsilon M hT i top s ω ^ p * vecNorm (B y.1 ω) ^ p)) ∂completedLaw M) =
      ∫⁻ i, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hT i.1 top s ω) ^ p *
        ENNReal.ofReal (vecNorm (B i.2.1 ω)) ^ p ∂completedLaw M) ∂ν := by
    rw [so_lintegral_pairCellAvg_sections hT (μ := completedLaw M)
      (f := fun z ↦ soUpsilon M hT z.2.1 top s z.1 ^ p * vecNorm (B z.2.2.1 z.1) ^ p)
      (fun i ↦ ((hUm i.1).pow_const p).mul ((hB i.2.1).pow_const p))
      (fun z ↦ mul_nonneg (Real.rpow_nonneg (hU₀ _ _) _) (Real.rpow_nonneg (vecNorm_nonneg _) _))]
    exact lintegral_congr fun i ↦ lintegral_congr fun ω ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hU₀ _ _) _),
        ENNReal.ofReal_rpow_of_nonneg (hU₀ _ _) hp₀, ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp₀]
  refine so_pair_mixed_bound_of_moments (fun ω i _ ↦ soUpsilon M hT i top s ω)
    (fun ω _ y ↦ vecNorm (v y.1 ω)) (fun ω _ y ↦ vecNorm (D y.1 ω))
    (fun i _ ↦ hUm i) (fun _ y ↦ hvm y.1) (fun _ y ↦ hDm y.1) (fun ω i _ ↦ hU₀ i ω)
    (fun _ _ _ ↦ vecNorm_nonneg _) (fun _ _ _ ↦ vecNorm_nonneg _) hq hqp hγ hpγ hC ?_
    ((hsec hDm).trans_le hdef)
  rw [hsec hvm]
  refine (lintegral_mono fun i ↦ ?_).trans
    ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_le (mul_le_mul' le_rfl hmean))
  have H := so_lintegral_shell_product M
    (((hU i.1).pow_const p).mono (Block.blk_shellSigma_mono M
      (fun _ hz ↦ ⟨hkL'.trans_lt hz.1, hz.2⟩)) le_rfl) ((hv i.2.1).pow_const p)
  exact H.trans_le (mul_le_mul' (hUp i.1) le_rfl)

/-- The weighted `p`-th moment of the chain defect, averaged over the cells. -/
theorem so_chain_defect_of_order (a : ℝ) (ha : 1 ≤ a) (hC : Interfaces.TwoLevelCFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C' c₀ : ℝ, 1 ≤ C' ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    ∀ s : ℕ, 2 ≤ s → s ≤ top →
    let k₀ := soScale n L' L w (s - 2)
    let k := soScale n L' L w (s - 1)
    let l := soScale n L' L w s
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hs' : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l),
    let I := Σ i : pairIndex d n L' L m, pairCells d n L' i.1
    let ν : Measure I := (Nat.card I : ℝ≥0∞)⁻¹ • Measure.count
    (∫⁻ i, (∫⁻ ω, ENNReal.ofReal (soUpsilon M hs i.1 top s ω) ^ p *
      ENNReal.ofReal (vecNorm (so_chain_defect M hs' e' i.2.1 ω)) ^ p ∂completedLaw M) ∂ν) ≤
        ENNReal.ofReal (C' ^ (3 : ℕ) * p * γ) ^ p * structureFunction M n e e' p k₀ := by
  obtain ⟨JE, HE⟩ := so_upsilon_moments_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨gI, hgI, HI⟩ := Second.structureFunction_base_of_one_le d hd hcstar
  refine ⟨max JE 1, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  let Nstar := j + 3 * J + 3
  obtain ⟨D, Cw, cw, hCw, hcw, HW⟩ := so_defect_weighted_p_of_order a ha hC d hd cstar κ hcstar hκ J₀ Nstar
    (by dsimp only [Nstar]; omega)
  obtain ⟨Ce, ce, hCe, hce, HE⟩ := HE J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀ D
  let C := max Cw Ce
  let c₀ := min cw ce
  have hC₁ : 1 ≤ C := hCw.trans (le_max_left _ _)
  have hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hcw.1 hce.1, (min_le_left _ _).trans hcw.2⟩
  refine ⟨C, c₀, hC₁, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨gw, hgw, HW⟩ := HW c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨ge, hge, HE⟩ := HE c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min gw (min ge gI), ⟨lt_min hgw.1 (lt_min hge.1 hgI.1),
    (min_le_left _ _).trans hgw.2⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' w top s hs hst k₀ k l hsT hsT' I₀ ν
  have hγw : γ ≤ gw := hr.2.1.trans (min_le_left _ _)
  have hγe : γ ≤ ge := hr.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγi : γ ≤ gI := hr.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hCe₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Ce := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hCe
  obtain ⟨_, hh₄, _, hpγ, hsmall, -⟩ :=
    Second.orderRange_blockLength_range ha hκ.1 hc.1 (hc.2.trans hc₀.2)
      (by exact (min_le_left gw _).trans hgw.2) hr
  have hMγ : M.gamma = γ := hM.1
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg (by have := r.2; omega)
  have hhpos : 0 < h := by dsimp only [h]; rw [hMγ]; omega
  have hJ' : 1 ≤ J := (le_max_right _ _).trans hJ
  have hsc : IsTwoScales n h J₀ Nstar 0 k₀ k l ∧ k ≤ L' ∧
      (k₀ = n + 2 ∨ ∃ a : ℕ, a ≤ b - 1 ∧ k₀ = residueScale n (blockLength κ M.gamma) r a) := by
    have H := so_chain_scales (L := L) hhpos r.2 hJ' hj hJ₀ hb
      (show L' = residueScale n h r ((b : ℤ) - 1 - j) by rwa [hh])
      (show L = residueScale n h r ((b : ℤ) - 1) by rwa [hh])
      hs (show s ≤ soTop n L' ((J : ℤ) * h) by rw [hh]; exact hst)
    simpa only [hh] using H
  have hlL : l ≤ L := by
    rcases hst.lt_or_eq with ht | hEq
    · have hl' : l ≤ L' := by
        dsimp only [l]
        rw [soScale_of_lt (by omega) ht]
        have := mul_nonneg (show 0 ≤ (top : ℤ) - 1 - s by omega)
          (show 0 ≤ w by dsimp only [w]; exact mul_nonneg (by positivity) (hh ▸ Int.natCast_nonneg h))
        exact sub_le_self _ this
      exact hl'.trans hsT.2.1
    · dsimp only [l]
      rw [hEq, soScale_top]
  have hroot : ∃ r₀ : Fin h, ∃ a : ℕ,
      k₀ = residueScale n (blockLength κ M.gamma) r₀ a ∧ AlmostMonotone M n e e' p κ r₀ 2 a := by
    rcases hsc.2.2 with heq | ⟨a, ha, heq⟩
    · let r₀ : Fin h := ⟨0, hhpos⟩
      have hpI : p ≤ γ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, ← one_div]
        exact (le_div_iff₀ (Real.sqrt_pos.2 hr.1)).2 hsmall
      obtain ⟨hpos, hfin⟩ := HI γ hr.1 hγi M hM hrot n e e' he he' p hp hpI
      refine ⟨r₀, 0, ?_, so_base_almostMonotone M e e' p κ r₀ rfl hpos hfin⟩
      simp only [heq, residueScale, r₀, Nat.cast_zero, zero_mul, add_zero]
    · exact ⟨r, a, heq, fun u v huv hv ↦ hH u v huv (hv.trans ha)⟩
  obtain ⟨r₀, a, hres, hAM⟩ := hroot
  let I := cellIndex d n (m - 2)
  let iOf (y : I) := ((Proof.pairCellEquiv hsT).symm y).1
  let X (y : I) ω := soUpsilon M hsT (iOf y) top s ω
  have hX₀ (y : I) (ω : ℤ → ShellField d) : 0 ≤ X y ω := by
    dsimp only [X, soUpsilon]
    split <;> positivity
  have hXu (y : I) := HE γ p ⟨hr.1, hγe, hp, hr.2.2.2⟩ M hM hrot n e e' he he' r b hb hH
    m L L' hm hL hL' hsT (iOf y) top s
  have hXm (y : I) : Measurable[sigmaIoc M L' m] (X y) := by
    have h := (hXu y).1.ennreal_toReal
    rw [show X y = fun ω ↦ (ENNReal.ofReal (X y ω)).toReal from
      funext fun ω ↦ (ENNReal.toReal_ofReal (hX₀ y ω)).symm]
    exact h
  have hXc {f : ℤ} (hf : n + 2 ≤ f) (hf' : f ≤ L') (y z : I)
      (heq : soCentre n f y.1 = soCentre n f z.1) : X y = X z := by
    exact congrArg (fun i ↦ soUpsilon M hsT i top s) (so_top_pair_eq_of_same_centre hsT hf hf' y z heq)
  let t : ℝ := 2 * (16 * ((D : ℝ) + 3)) * p
  have ht : 1 ≤ t := by
    dsimp only [t]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith only [hp, mul_nonneg hD (show 0 ≤ p by linarith only [hp])]
  have hXLp (y : I) : eLpNorm (fun ω ↦ ENNReal.ofReal (X y ω)) (ENNReal.ofReal t) (completedLaw M) ≤
      ENNReal.ofReal Ce := by
    have hm := (hXu y).1.mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc L' m))) le_rfl
    refine @so_ennreal_eLpNorm_le _ (completedSigma M) (completedLaw M) _
      hm.aemeasurable t ht _ hCe₁ ((hXu y).2 t ⟨ht, ?_⟩)
    dsimp only [t]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by linarith only [hp])
  have hkL' := hsc.2.1
  have hk₀L' := hsT'.2.1.trans hkL'
  have hHR := HW γ p ⟨hr.1, hγw, hr.2.2⟩ M hM hrot n e e' he he' r₀ a hAM k₀ k l m hsc.1
    (hlL.trans hsT.2.2) hres X hX₀ (fun y ↦ (hXm y).mono (so_sigmaIoc_le_sigmaGT M hk₀L') le_rfl)
    (hXc hsT'.1 hk₀L') (ENNReal.ofReal Ce) hXLp
  clear HI HE HW
  let B (y : I) (ω : ℤ → ShellField d) := vecNorm (so_chain_defect M hsT' e' y.1 ω)
  have H := hHR.trans (mul_le_mul' (ENNReal.rpow_le_rpow (so_chain_moment_coeff (γ := γ) hCw hCe hC₁
    (le_max_left _ _) (le_max_right _ _) hr.1.le (zero_le_one.trans hp)) (zero_le_one.trans hp)) le_rfl)
  have h := @so_parent_moment_sections _ (completedSigma M) (completedLaw M) _ _ _ _ _ hsT X B
    (fun y ↦ ((hXm y).mono (completion_le_completedSigma M (shellsSigma_le_pi (Set.Ioc L' m)))
      le_rfl).aemeasurable)
    (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp (so_measurable_completed M
      (so_chain_defect_aemeasurable M hM hrot hsT' y.1 e'))).aemeasurable)
    hX₀ (fun _ _ ↦ vecNorm_nonneg _) p (zero_le_one.trans hp)
  have H := h.trans_le H
  simpa only [X, iOf, Equiv.symm_apply_apply, B, Proof.pairCellEquiv_apply_val] using H

/-- Step 1: the first term in (e.so.two) is bounded by the stated mixed-moment estimate. -/
theorem so_chain_first_of_order (a : ℝ) (ha : 1 ≤ a) (hC : Interfaces.TwoLevelCFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C' c₀ : ℝ, 1 ≤ C' ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    ∀ s : ℕ, 2 ≤ s → s ≤ top →
    let k₀ := soScale n L' L w (s - 2)
    let k := soScale n L' L w (s - 1)
    let l := soScale n L' L w s
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hs' : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l),
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
        soUpsilon M hs i top s ω ^ p * vecNorm (soEta M (hs'.1.trans hs'.2.1) e' y.1 ω) ^ (p - q) *
          vecNorm (so_chain_defect M hs' e' y.1 ω) ^ q)) ∂completedLaw M) ≤
        ENNReal.ofReal (2 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * structureFunction M n e e' p k := by
  obtain ⟨JE, HE⟩ := so_upsilon_moments_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨JD, HD⟩ := so_chain_defect_of_order a ha hC d hd cstar κ hcstar hκ
  refine ⟨max 1 (max JE JD), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨CE, cE, hCE, hcE, HE⟩ := HE J j J₀ (by omega) hj hJ₀ 0
  obtain ⟨CD, cD, hCD, hcD, HD⟩ := HD J j J₀ (by omega) hj hJ₀
  refine ⟨max CE CD, min cE cD, hCE.trans (le_max_left _ _),
    ⟨lt_min hcE.1 hcD.1, (min_le_left _ _).trans hcE.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨gE, hgE, HE⟩ := HE c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨gD, hgD, HD⟩ := HD c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min gE gD, ⟨lt_min hgE.1 hgD.1, (min_le_left _ _).trans hgE.2⟩, ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' w top s hs hst k₀ k l hT hs' q hq hqp
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hγ := hr.2.1.trans (min_le_left _ _)
  have hpγ := (Second.orderRange_blockLength_range ha hκ.1 hc.1
    (hc.2.trans ((min_le_left _ _).trans hcE.2)) ((min_le_left gE gD).trans hgE.2) hr).2.2.2.1
  have hh : 0 ≤ blockLength κ M.gamma := by have := r.2; omega
  have hkL' : k ≤ L' := by
    have := so_chain_scale_le_last (L := L) (n := n) (L' := L')
      (mul_nonneg (Int.natCast_nonneg J) hh) (show 1 ≤ s - 1 by omega) (show s - 1 < top by omega)
    exact this
  have hmono : structureFunction M n e e' p k₀ ≤ 2 * structureFunction M n e e' p k := by
    have H := so_mono M n e e' p κ r (by omega : 1 ≤ J) (by omega : J + j + 1 ≤ b) hH hL hL'
      (s := s - 1) (by omega) (by omega : s - 1 ≤ top)
    simpa only [show s - 1 - 1 = s - 2 by omega] using H
  have hU (i : pairIndex d n L' L m) := HE γ p ⟨hr.1, hγ, hp, hr.2.2.2⟩ M hM hrot n e e' he he' r b hb hH
    m L L' hm hL hL' hT i top s
  have hD := HD γ p ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩ M hM hrot n e e' he he' r b hb hH
    m L L' hm hL hL' s hs hst hT hs'
  have hcoef : CD ^ (3 : ℕ) * p * γ ≤ max CE CD ^ (3 : ℕ) * p * γ := by
    have := hr.1.le
    have : CD ≤ max CE CD := le_max_right _ _
    gcongr
  exact so_chain_first_of_vectors M hT hkL' top s (soEta M (hs'.1.trans hs'.2.1) e')
    (so_chain_defect M hs' e') (so_eta_norm_measurable M _ e')
    (fun y ↦ (rootNear_continuous_vecNorm.measurable.comp (so_measurable_completed M
      (so_chain_defect_aemeasurable M hM hrot hs' y e'))).ennreal_ofReal)
    (fun i ↦ (hU i).1) (γ := γ) hq hqp hr.1.le hpγ (hCE.trans (le_max_left _ _))
    (fun i ↦ ((hU i).2 p ⟨hp, by norm_num; linarith only [hp]⟩).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (so_chain_eta_average_of_one_le M hd ⟨hr.1, hγ.trans hgE.2⟩ hcstar hM hrot _
      (hkL'.trans (hT.2.1.trans hT.2.2)) hT e e' he he' hp)
    (hD.trans ((mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hcoef)
      (zero_le_one.trans hp)) hmono).trans_eq (by ac_rfl)))

/-- Step 1: the first term in (e.so.two) is bounded by the stated mixed-moment estimate. -/
theorem so_chain_first_of_if (hC : AnomalousScaling.Interfaces.TwoLevelCStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C' c₀ : ℝ, 1 ≤ C' ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    let w := (J : ℤ) * blockLength κ M.gamma
    let top := soTop n L' w
    ∀ s : ℕ, 2 ≤ s → s ≤ top →
    let k₀ := soScale n L' L w (s - 2)
    let k := soScale n L' L w (s - 1)
    let l := soScale n L' L w s
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hs' : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l),
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg (fun (i : pairIndex d n L' L m) y ↦
        soUpsilon M hs i top s ω ^ p * vecNorm (soEta M (hs'.1.trans hs'.2.1) e' y.1 ω) ^ (p - q) *
          vecNorm (so_chain_defect M hs' e' y.1 ω) ^ q)) ∂completedLaw M) ≤
        ENNReal.ofReal (2 * C' ^ (4 : ℕ) * Real.sqrt (q * γ)) ^ q * structureFunction M n e e' p k := by
  exact so_chain_first_of_order 2 (by norm_num) hC d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
