module

public import AnomalousScaling.FirstOrder.OneShellA.Family
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.FirstOrder.Good.Good
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Bottom
import AnomalousScaling.FirstOrder.OneShellA.Cap
import AnomalousScaling.FirstOrder.OneShellA.Second
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The bounds for one sample

The three estimates of the proof of Proposition `p.oneshell`(a) for a sample `ω`, entry by
entry: the cap `(e.fo.cap)` of every `G_a`, the bound of `G_0` on the good event (Step 1,
`sections/13-first-order.tex:434-441`) and the bound of `δ²_a` on the good event
(Step 2, `13:448-479`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg matrixOperatorNorm)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

private theorem osa_basis (b : Fin d) : vecNorm (Pi.single b (1 : ℝ) : Vec d) = 1 := by
  have h := PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) b (1 : ℝ)
  rwa [norm_one] at h

private theorem osa_entry_le (A : Mat d) (a b : Fin d) {c : ℝ}
    (h : vecNorm (matVecMul A (Pi.single b 1)) ≤ c) : |A a b| ≤ c := by
  have he : matVecMul A (Pi.single b 1) a = A a b := by
    change ∑ j, A a j * (Pi.single b (1 : ℝ) : Vec d) j = _
    simp [Pi.single_apply]
  rw [← he, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (matVecMul A (Pi.single b 1))) a).trans h

variable [NeZero d]

/-- A solution with the datum `ξ` in `□_m` or `W_z`. -/
private theorem osa_solution (M : ABKModel d) (x : Vec d) (l c : ℤ) (ω : ℤ → ShellField d)
    (ξ : Vec d) : ∃ u : H1Function (cube x l),
      IsDivFormWeakSolutionOn (coeffField M.nu c ω).toFun (cube x l) u 0 ∧
        ∃ z : H10Function (cube x l), z.toH1Function.toFun =ᵐ[volume.restrict (cube x l)]
          fun y ↦ u.toFun y - vecDot ξ y :=
  osa_exists_solution (compare_cube_domain x l).1 (cube_isDomain x l)
    (coeffField_isUniformlyElliptic M.nu_pos c ω (cube_isDomain x l).2.1) ξ

omit [NeZero d] in
private theorem osa_memLp_sub (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (u : H1Function (cube (latticePt n (0 : Fin d → ℤ)) m))
    (v : H1Function (cube (latticePt n i.1.1) L)) :
    MemLp (fun y ↦ u.toFun y - v.toFun y) 2
      (volume.restrict (cube (latticePt n i.1.2) L')) :=
  (u.memL2.mono_measure (Measure.restrict_mono ((osa_sub₁ hs i).trans (osa_sub₂ hs i))
    le_rfl)).sub (v.memL2.mono_measure (Measure.restrict_mono (osa_sub₁ hs i) le_rfl))

/-- `G_a ξ = ∇ℓ(u - v, W')`. -/
private theorem osaG_apply (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (k : ℤ) (ω : ℤ → ShellField d) (ξ : Vec d)
    {u : H1Function (cube (latticePt n (0 : Fin d → ℤ)) m)}
    {v : H1Function (cube (latticePt n i.1.1) L)}
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu k ω).toFun
      (cube (latticePt n (0 : Fin d → ℤ)) m) u 0)
    (hubc : ∃ z : H10Function (cube (latticePt n (0 : Fin d → ℤ)) m),
      z.toH1Function.toFun =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
        fun y ↦ u.toFun y - vecDot ξ y)
    (hv : IsDivFormWeakSolutionOn (coeffField M.nu (min L k) ω).toFun
      (cube (latticePt n i.1.1) L) v 0)
    (hvbc : ∃ z : H10Function (cube (latticePt n i.1.1) L),
      z.toH1Function.toFun =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
        fun y ↦ v.toFun y - vecDot (matVecMul (1 + osaT M i k ω) ξ) y) :
    matVecMul (osaG M hs i k ω) ξ = affineSlope (cube (latticePt n i.1.2) L')
      (cube_isDomain _ _) ((osa_memLp_sub hs i u v).toLp _) :=
  osa_compareSlope_apply (compare_cube_domain _ _).1 (compare_cube_domain _ _).1
    (cube_isDomain _ _) (cube_isDomain _ _) (cube_isDomain _ _) (osa_sub₁ hs i)
    (osa_sub₂ hs i) _ _ _ ξ hu hubc hv hvbc _

/-- **`(e.fo.cap)`** for the `G_a`. -/
theorem osa_cap_sample (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (n L' L m : ℤ)
      (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (σ : ℝ), 0 < σ →
      ∀ (k : ℤ) (ω : ℤ → ShellField d) (a b : Fin d),
        |osaG M hs i k ω a b| ≤ C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((m : ℝ) - L')) *
          ((1 + foError (s / 8) σ (latticePt n 0) m (coeffField M.nu k ω).toFun) ^ 2 +
            (1 + foError (s / 8) σ (latticePt n i.1.1) L
              (coeffField M.nu (min L k) ω).toFun) ^ 2 *
                (1 + matrixOperatorNorm (osaT M i k ω))) := by
  obtain ⟨C, hC, H⟩ := osa_cap d hd hs0 hs2
  refine ⟨C, hC, fun M n L' L m hs i σ hσ k ω a b ↦ osa_entry_le _ a b ?_⟩
  obtain ⟨u, hu, hubc⟩ := osa_solution M (latticePt n (0 : Fin d → ℤ)) m k ω (Pi.single b 1)
  obtain ⟨v, hv, hvbc⟩ := osa_solution M (latticePt n i.1.1) L (min L k) ω
    (matVecMul (1 + osaT M i k ω) (Pi.single b 1))
  rw [osaG_apply M hs i k ω _ hu hubc hv hvbc]
  have h := H L' L m hs.2.1 hs.2.2 _ _ _ (osa_sub₁ hs i) (osa_sub₂ hs i) _ _
    (coeffField_isUniformlyElliptic M.nu_pos k ω (cube_isDomain _ m).2.1)
    (coeffField_isUniformlyElliptic M.nu_pos (min L k) ω (cube_isDomain _ L).2.1)
    M.nu M.nu_pos (Filter.Eventually.of_forall fun y ↦ osa_symmPart_coeffField _ _ _ y)
    (Filter.Eventually.of_forall fun y ↦ osa_symmPart_coeffField _ _ _ y) σ hσ
    (osaT M i k ω) (Pi.single b 1) u v hu hubc hv hvbc (osa_memLp_sub hs i u v)
  rwa [osa_basis, mul_one] at h

/-- **Step 1** for the sample: the bound of `G_0` on the good event of the family of the first
shell above `L'`. -/
theorem osa_bottom_sample (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ)
    (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ} (hs0 : 0 < s)
    (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → 6 ≤ h →
      ∀ (M : ABKModel d) (n L' L m : ℤ), m - L = h → L - L' = j * h →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (σ : ℝ), 0 < σ →
      ∀ ω : ℤ → ShellField d,
      IsFoGood s σ L' (εbar / (2 * j * h)) (fun p : Fin 3 × Fin 2 ↦ osaX i p.2)
        (fun p ↦ ![m, L] p.2) (fun p ↦ osaEta M L m (L' + 1) ω p.1 p.2) →
      ∀ a b : Fin d, |osaG M hs i L' ω a b| ≤ C *
        (foError (1 / 16) σ (latticePt n 0) m (coeffField M.nu L' ω).toFun +
          foError (1 / 16) σ (latticePt n i.1.1) L (coeffField M.nu L' ω).toFun +
          ∑ t ∈ Finset.Ioc (L - 6) (m - 2),
            foError (1 / 16) σ (latticePt n i.1.2) t (coeffField M.nu L' ω).toFun) := by
  have hNr : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
  have hs8 : s ≤ 1 / 8 := by
    have := le_mul_of_one_le_right (show 0 ≤ s * 128 by positivity) hNr
    linarith only [this, hsN, hs0]
  obtain ⟨Cg, εg, hCg, hεg, -, Hg⟩ := fo_good d hd hκ hκ1 j Nstar hj hN hs0 hsN
  obtain ⟨Cb, εb, hCb, hεb, Hb⟩ := osa_bottom d hd hs0 hs8
  refine ⟨Cb * Cg, min εg εb, mul_pos hCb hCg, lt_min hεg hεb, ?_⟩
  intro γ hγ hγ256 h hh h6 M n L' L m hmL hLL hs i σ hσ ω hgood a b
  refine osa_entry_le _ a b ?_
  have hjh : 6 ≤ j * h := le_trans h6 (Nat.le_mul_of_pos_left h (by omega))
  have h2h : 2 * h ≤ j * h := Nat.mul_le_mul_right h hj
  have hjhz : ((j * h : ℕ) : ℤ) = L - L' := by
    rw [hLL]
    push_cast
    rfl
  have hL6 : L' + 6 ≤ L := by omega
  have hLm : L + 2 ≤ m := by omega
  have hmL' : m - L' = ((j : ℤ) + 1) * h := by
    have : m - L' = (m - L) + (L - L') := by ring
    rw [this, hmL, hLL]
    ring
  obtain ⟨hlat, -, hz, hz'⟩ := osa_geometry hs i
  have hinner := osa_isFoInner hs (by omega) hLm i
  set η : CoeffField d := (coeffField M.nu L' ω).toFun with hη
  have hηV : ∀ c : Fin 2, osaEta M L m (L' + 1) ω 0 c = η := fun c ↦ by
    have h : min (![m, L] c) (![L' + 1 - 1, L' + 1, L' + 1] (0 : Fin 3)) = L' := by
      fin_cases c <;> simp <;> omega
    unfold osaEta
    rw [h]
    rfl
  have hηU : ∀ (x : Vec d) (l : ℤ), IsUniformlyElliptic (cube x l) η := fun x l ↦
    coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain x l).2.1
  have hsymm : ∀ (x : Vec d) (l : ℤ), ∀ᵐ y ∂volume.restrict (cube x l),
      symmPart (η y) = M.nu • (1 : Mat d) := fun x l ↦
    Filter.Eventually.of_forall fun y ↦ osa_symmPart_coeffField _ _ _ y
  have hgood' : IsFoGood s σ L' (εg / (2 * j * h)) (fun p : Fin 3 × Fin 2 ↦ osaX i p.2)
      (fun p ↦ ![m, L] p.2) (fun p ↦ osaEta M L m (L' + 1) ω p.1 p.2) := fun p y l hy ↦
    (hgood p y l hy).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have hbounds : ∀ c : Fin 2, L' ≤ ![m, L] c ∧ ![m, L] c ≤ m := fun c ↦ by
    fin_cases c <;> simp <;> omega
  have H := fun c : Fin 2 ↦ ((Hg γ hγ hγ256 h hh σ M.nu hσ M.nu_pos L' m hmL'
    (fun p : Fin 3 × Fin 2 ↦ osaX i p.2) (fun p ↦ ![m, L] p.2)
    (fun p ↦ osaEta M L m (L' + 1) ω p.1 p.2) (fun p ↦ hlat p.2) (fun p ↦ hbounds p.2)
    (fun p ↦ osaEta_elliptic M i _ ω p.1 p.2)
    (fun p ↦ Filter.Eventually.of_forall fun y ↦ osa_symmPart_coeffField _ _ _ y)
    hgood' (0, c)).2 (L' + 1) (by omega) (by fin_cases c <;> simp <;> omega)).1
  obtain ⟨u, hu, hubc⟩ := osa_solution M (latticePt n (0 : Fin d → ℤ)) m L' ω (Pi.single b 1)
  obtain ⟨v, hv, hvbc⟩ := osa_solution M (latticePt n i.1.1) L L' ω (Pi.single b 1)
  have hT : matVecMul (1 + osaT M i L' ω) (Pi.single b 1) = Pi.single b 1 := by
    rw [osaT_of_le M i hs.2.1, add_zero]
    exact Matrix.one_mulVec _
  have hmin : min L L' = L' := min_eq_right hs.2.1
  rw [osaG_apply M hs i L' ω (Pi.single b 1) hu hubc (v := v) (by rwa [hmin])
    (by rwa [hT])]
  have hU := H 0 (Pi.single b 1) u (by rw [hηV]; exact hu) hubc
  have hW := H 1 (Pi.single b 1) v (by rw [hηV]; exact hv) hvbc
  rw [osa_basis, mul_one] at hU hW
  have hEu : foEnergy σ M.nu (cube (latticePt n (0 : Fin d → ℤ)) m) u.grad ≤ Cg :=
    (ENNReal.ofReal_le_ofReal_iff hCg.le).1 (le_self_add.trans hU.1)
  have hEv : foEnergy σ M.nu (cube (latticePt n i.1.1) L) v.grad ≤ Cg :=
    (ENNReal.ofReal_le_ofReal_iff hCg.le).1 (le_self_add.trans hW.1)
  have hEt : ∀ t ∈ Finset.Ioc (L - 6) (m - 2),
      foEnergy σ M.nu (cube (latticePt n i.1.2) t) u.grad ≤ Cg := fun t ht ↦ by
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ioc.1 ht
    have hin1 := hinner.1 t (by omega) ht2
    have hin : IsFoInner 4 L' (osaX i 0) m (latticePt n i.1.2) t :=
      isFoInner_of le_rfl hin1.1.1 hin1.2.1 hin1.1.2.2.1
        (hin1.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_three _)))
    have hmem : MemLp u.toFun 2 (volume.restrict (cube (latticePt n i.1.2) t)) :=
      u.memL2.mono_measure (Measure.restrict_mono hin.1.2.2.2 le_rfl)
    have h := (hU.2.2.1 _ t hin hmem).1
    exact (le_add_of_nonneg_left (mul_nonneg (zpow_nonneg zero_le_three _)
      (normalizedL2On_nonneg _ _))).trans h
  have hsum : ∑ t ∈ Finset.Icc L' (L - 6), foError (s / 8) σ (latticePt n i.1.2) t η ≤ εb := by
    have hterm : ∀ t ∈ Finset.Icc L' (L - 6),
        foError (s / 8) σ (latticePt n i.1.2) t η ≤ εb / (2 * j * h) := fun t ht ↦ by
      obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
      have hin := (hinner.1 t ht1 (by omega)).1
      have h := hgood (0, 0) _ t hin
      change foError (s / 8) σ _ t (osaEta M L m (L' + 1) ω 0 0) ≤ _ at h
      rw [hηV] at h
      exact h.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    have hcard : (Finset.Icc L' (L - 6)).card ≤ j * h := by
      rw [Int.card_Icc]
      omega
    have hjh0 : (0 : ℝ) < j * h := by
      have : 0 < j * h := by omega
      exact_mod_cast this
    have hcr : (((Finset.Icc L' (L - 6)).card : ℕ) : ℝ) ≤ j * h := by exact_mod_cast hcard
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcr (div_nonneg hεb.le (by positivity))).trans ?_
    rw [show (2 : ℝ) * j * h = j * h * 2 by ring, ← div_div, div_right_comm,
      mul_div_cancel₀ _ hjh0.ne']
    exact half_le_self hεb.le
  have h := Hb L' L m hL6 hLm _ _ _ hz hz' η (hηU _ _) M.nu M.nu_pos (hsymm _ _) σ hσ
    (Pi.single b 1) u v hu hubc hv hvbc Cg hEu hEv hEt hsum (osa_memLp_sub hs i u v)
  exact h

/-- The size of the shell `k` near `□_m`. -/
@[expose] noncomputable def osaS (n m k : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  (Root.shellSize 0 k (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m)) (ω k)).toReal

/-- **Step 2** for the sample: `δ²_a` is quadratic in the shell on the good event. -/
theorem osa_second_sample (d : ℕ) [NeZero d] (hd : 2 ≤ d) {κ : ℝ} (hκ : 2 / 3 < κ)
    (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ} (hs0 : 0 < s)
    (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → 2 ≤ h →
      ∀ (M : ABKModel d) (n L' L m : ℤ), m - L = h → L - L' = j * h →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (σ : ℝ), 0 < σ →
      ∀ (k : ℤ), L' < k → k ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      IsFoGood s σ L' (εbar / (2 * j * h)) (fun p : Fin 3 × Fin 2 ↦ osaX i p.2)
        (fun p ↦ ![m, L] p.2) (fun p ↦ osaEta M L m k ω p.1 p.2) →
      ∀ a b : Fin d,
        |(osaG M hs i k ω + osaG M hs i k (osaNeg k ω) - (2 : ℝ) • osaG M hs i (k - 1) ω)
            a b| ≤
          C * (σ⁻¹ * osaS n m k ω) ^ 2 * (h : ℝ) ^ 2 *
            (1 + γ ^ (-(1 / 128) : ℝ) * foSigma s σ L' m (fun p : Fin 3 × Fin 2 ↦ osaX i p.2)
              (fun p ↦ ![m, L] p.2) (fun p ↦ osaEta M L m k ω p.1 p.2)) ^ 2 := by
  obtain ⟨C, εbar, hC, hεbar, hεbar1, H⟩ := osa_second d hd hκ hκ1 j Nstar hj hN hs0 hsN
  refine ⟨2 * C, εbar, by positivity, hεbar, hεbar1, ?_⟩
  intro γ hγ hγ256 h hh h2 M n L' L m hmL hLL hs i σ hσ k hk hkm ω hω hgood a b
  refine osa_entry_le _ a b ?_
  have h2h : 2 * h ≤ j * h := Nat.mul_le_mul_right h hj
  have hjhz : ((j * h : ℕ) : ℤ) = L - L' := by
    rw [hLL]
    push_cast
    rfl
  have hLm : L + 2 ≤ m := by omega
  have hL2 : L' + 2 ≤ L := by omega
  have hmL' : m - L' = ((j : ℤ) + 1) * h := by
    have : m - L' = (m - L) + (L - L') := by ring
    rw [this, hmL, hLL]
    ring
  obtain ⟨hlat, -, -, -⟩ := osa_geometry hs i
  have hinner := osa_isFoInner hs hL2 hLm i
  have hbounds : ∀ c : Fin 2, L' ≤ ![m, L] c ∧ ![m, L] c ≤ m := fun c ↦ by
    fin_cases c <;> simp <;> omega
  set ξ : Vec d := Pi.single b 1 with hξ
  set ς := foSigma s σ L' m (fun p : Fin 3 × Fin 2 ↦ osaX i p.2)
    (fun p ↦ ![m, L] p.2) (fun p ↦ osaEta M L m k ω p.1 p.2) with hς
  set B : ℝ := C * (σ⁻¹ * osaS n m k ω) ^ 2 * (h : ℝ) ^ 2 *
    (1 + γ ^ (-(1 / 128) : ℝ) * ς) ^ 2 with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hbox := cube_isDomain (latticePt n i.1.2) L'
  set S := (osa_isLinearMap_affineSlope hbox).mk' _ with hS
  -- Step 2 on a domain on which the three fields differ by the shell
  have hstep : ∀ c : Fin 2, k ≤ ![m, L] c →
      ∀ u : Fin 3 → H1Function (cube (osaX i c) (![m, L] c)),
      (∀ e, IsDivFormWeakSolutionOn (osaEta M L m k ω e c) (cube (osaX i c) (![m, L] c))
        (u e) 0) →
      (∀ e, ∃ w : H10Function (cube (osaX i c) (![m, L] c)), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube (osaX i c) (![m, L] c))]
          fun y ↦ (u e).toFun y - vecDot ξ y) →
      ∀ hF : MemLp (fun y ↦ (u 1).toFun y + (u 2).toFun y - 2 * (u 0).toFun y) 2
        (volume.restrict (cube (latticePt n i.1.2) L')),
        vecNorm (S (hF.toLp _)) ≤ B := by
    intro c hkc u hu hubc hF
    have hmin1 : min (![m, L] c) k = k := min_eq_right hkc
    have hmin0 : min (![m, L] c) (k - 1) = k - 1 := min_eq_right (by omega)
    have hη0 : ∀ y, osaEta M L m k ω 0 c y = coeffField M.nu (k - 1) ω y := fun y ↦ by
      change coeffField M.nu (min (![m, L] c) (k - 1)) ω y = _
      rw [hmin0]
    have hη1 : ∀ y, osaEta M L m k ω 1 c y = osaEta M L m k ω 0 c y + ω k y := fun y ↦ by
      rw [hη0]
      change coeffField M.nu (min (![m, L] c) k) ω y = _
      rw [hmin1]
      exact (osa_coeffField_shell M.nu hω k y).1
    have hη2 : ∀ y, osaEta M L m k ω 2 c y = osaEta M L m k ω 0 c y - ω k y := fun y ↦ by
      rw [hη0]
      change coeffField M.nu (min (![m, L] c) k) (osaNeg k ω) y = _
      rw [hmin1]
      exact (osa_coeffField_shell M.nu hω k y).2
    have h := H γ hγ hγ256 h hh (by omega) σ M.nu hσ M.nu_pos L' m hmL' (osaX i) ![m, L]
      (osaEta M L m k ω) hlat hbounds (fun e c ↦ osaEta_elliptic M i k ω e c)
      (fun e c ↦ Filter.Eventually.of_forall fun y ↦ osa_symmPart_coeffField _ _ _ y)
      hgood c (ω k) k hk hkc hη1 hη2 ξ u hu hubc _ (hinner.2 c) hF
    rw [hξ, osa_basis, mul_one] at h
    refine h.trans ?_
    have hsub : cube (osaX i c) (![m, L] c) ⊆ cube (latticePt n (0 : Fin d → ℤ)) m := by
      fin_cases c
      · exact Set.Subset.rfl
      · exact osa_sub₂ hs i
    have hsize : (Root.shellSize 0 k (foNbhd k (cube (osaX i c) (![m, L] c))) (ω k)).toReal ≤
        osaS n m k ω := by
      refine ENNReal.toReal_mono (AnomalousScaling.TwoLevel.chain_shellSize_ne_top k (ω k) ?_)
        (mul_le_mul' le_rfl (biSup_mono fun _ hx ↦ Set.add_subset_add_right hsub hx))
      exact (compare_cube_domain _ _).1.isBoundedDomain.isBounded.add
        (Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _)
    rw [hB]
    have h0 : 0 ≤ σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube (osaX i c) (![m, L] c)))
        (ω k)).toReal := mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_left hsize (inv_nonneg.2 hσ.le)) 2) hC.le)
      (sq_nonneg _)) (sq_nonneg _)
  -- the solutions in `□_m`
  obtain ⟨u0, hu0, hu0bc⟩ := osa_solution M (latticePt n (0 : Fin d → ℤ)) m (k - 1) ω ξ
  obtain ⟨u1, hu1, hu1bc⟩ := osa_solution M (latticePt n (0 : Fin d → ℤ)) m k ω ξ
  obtain ⟨u2, hu2, hu2bc⟩ := osa_solution M (latticePt n (0 : Fin d → ℤ)) m k (osaNeg k ω) ξ
  -- the solutions in `W_z`
  have hchild : ∃ v0 v1 v2 : H1Function (cube (latticePt n i.1.1) L),
      (IsDivFormWeakSolutionOn (coeffField M.nu (min L (k - 1)) ω).toFun _ v0 0 ∧
        ∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
            fun y ↦ v0.toFun y - vecDot (matVecMul (1 + osaT M i (k - 1) ω) ξ) y) ∧
      (IsDivFormWeakSolutionOn (coeffField M.nu (min L k) ω).toFun _ v1 0 ∧
        ∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
            fun y ↦ v1.toFun y - vecDot (matVecMul (1 + osaT M i k ω) ξ) y) ∧
      (IsDivFormWeakSolutionOn (coeffField M.nu (min L k) (osaNeg k ω)).toFun _ v2 0 ∧
        ∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
          =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
            fun y ↦ v2.toFun y -
              vecDot (matVecMul (1 + osaT M i k (osaNeg k ω)) ξ) y) ∧
      ∀ hF : MemLp (fun y ↦ v1.toFun y + v2.toFun y - 2 * v0.toFun y) 2
        (volume.restrict (cube (latticePt n i.1.2) L')), vecNorm (S (hF.toLp _)) ≤ B := by
    rcases le_or_gt k L with hkL | hkL
    · have hT : ∀ (e : ℤ), e ≤ L → ∀ ω₀, matVecMul (1 + osaT M i e ω₀) ξ = ξ := by
        intro e he ω₀
        rw [osaT_of_le M i he, add_zero]
        exact Matrix.one_mulVec _
      obtain ⟨v0, hv0, hv0bc⟩ := osa_solution M (latticePt n i.1.1) L (min L (k - 1)) ω ξ
      obtain ⟨v1, hv1, hv1bc⟩ := osa_solution M (latticePt n i.1.1) L (min L k) ω ξ
      obtain ⟨v2, hv2, hv2bc⟩ := osa_solution M (latticePt n i.1.1) L (min L k)
        (osaNeg k ω) ξ
      refine ⟨v0, v1, v2, ⟨hv0, by rwa [hT _ (by omega)]⟩, ⟨hv1, by rwa [hT _ hkL]⟩,
        ⟨hv2, by rwa [hT _ hkL]⟩, fun hF ↦ ?_⟩
      refine hstep 1 hkL ![v0, v1, v2] (fun e ↦ ?_) (fun e ↦ ?_) hF
      · fin_cases e
        exacts [hv0, hv1, hv2]
      · fin_cases e
        exacts [hv0bc, hv1bc, hv2bc]
    · obtain ⟨Γ, hΓ1, hΓ2⟩ := osaT_shell M i hkL ω
      have h0 : min L (k - 1) = L := min_eq_left (by omega)
      have h1 : min L k = L := min_eq_left hkL.le
      have h2 : (coeffField M.nu L (osaNeg k ω)).toFun = (coeffField M.nu L ω).toFun :=
        funext fun y ↦ osa_coeffField_neg_of_lt M.nu hω hkL y
      rw [h0, h1, h2]
      set ζ := matVecMul (1 + osaT M i (k - 1) ω) ξ with hζ
      obtain ⟨v, hv, z, hz⟩ := osa_solution M (latticePt n i.1.1) L L ω ζ
      obtain ⟨p, hp, q, hq⟩ := osa_solution M (latticePt n i.1.1) L L ω (matVecMul Γ ξ)
      have hη : IsUniformlyElliptic (cube (latticePt n i.1.1) L)
          (coeffField M.nu L ω).toFun :=
        coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1
      -- `v ± p` solve with the data `ζ ± Γξ`
      have hpm : ∀ c : ℝ, c = 1 ∨ c = -1 → ∃ w : H1Function (cube (latticePt n i.1.1) L),
          (∀ y, w.toFun y = v.toFun y + c * p.toFun y) ∧
          IsDivFormWeakSolutionOn (coeffField M.nu L ω).toFun _ w 0 ∧
            ∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
              =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
                fun y ↦ w.toFun y - (vecDot ζ y + c * vecDot (matVecMul Γ ξ) y) := by
        intro c hc
        have hflux : ∀ (F : H1Function (cube (latticePt n i.1.1) L))
            (φ : H10Function (cube (latticePt n i.1.1) L)),
            Integrable (fun y ↦ vecDot (matVecMul ((coeffField M.nu L ω).toFun y) (F.grad y))
              (φ.toH1Function.grad y)) (volume.restrict (cube (latticePt n i.1.1) L)) :=
          fun F φ ↦ integrable_finsetSum _ fun e _ ↦
            (MemLp.eval (compare_memVectorL2_flux hη F.grad_memVectorL2) e).integrable_mul
              (MemLp.eval φ.toH1Function.grad_memVectorL2 e)
        have hsol : ∀ w : H1Function (cube (latticePt n i.1.1) L),
            (∀ y, w.grad y = v.grad y + c • p.grad y) →
            IsDivFormWeakSolutionOn (coeffField M.nu L ω).toFun _ w 0 := fun w hw φ ↦ by
          have e1 := hv φ
          have e2 := hp φ
          simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at e1 e2 ⊢
          have he : (fun y ↦ vecDot (matVecMul ((coeffField M.nu L ω).toFun y) (w.grad y))
              (φ.toH1Function.grad y)) = fun y ↦
              vecDot (matVecMul ((coeffField M.nu L ω).toFun y) (v.grad y))
                  (φ.toH1Function.grad y) +
                c * vecDot (matVecMul ((coeffField M.nu L ω).toFun y) (p.grad y))
                  (φ.toH1Function.grad y) := by
            funext y
            have hm : matVecMul ((coeffField M.nu L ω).toFun y) (v.grad y + c • p.grad y) =
                matVecMul ((coeffField M.nu L ω).toFun y) (v.grad y) +
                  c • matVecMul ((coeffField M.nu L ω).toFun y) (p.grad y) :=
              (Matrix.mulVec_add _ _ _).trans (congrArg _ (Matrix.mulVec_smul _ _ _))
            rw [hw, hm]
            simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          rw [he, integral_add (hflux _ _) ((hflux _ _).const_mul c), integral_const_mul, e1,
            e2, mul_zero, add_zero]
        rcases hc with rfl | rfl
        · refine ⟨v + p, fun y ↦ ?_, hsol _ fun y ↦ ?_, z + q, ?_⟩
          · rw [one_mul]
            rfl
          · rw [one_smul]
            rfl
          · filter_upwards [hz, hq] with y e1 e2
            change z.toH1Function.toFun y + q.toH1Function.toFun y =
              v.toFun y + p.toFun y - _
            rw [e1, e2]
            ring
        · refine ⟨v + -p, fun y ↦ ?_, hsol _ fun y ↦ ?_, z + -q, ?_⟩
          · change v.toFun y + (-p).toFun y = _
            rw [H1Function.neg_toFun, neg_one_mul]
          · change v.grad y + (-p).grad y = _
            rw [H1Function.neg_grad, neg_one_smul]
          · filter_upwards [hz, hq] with y e1 e2
            change z.toH1Function.toFun y + (-q.toH1Function).toFun y =
              v.toFun y + (-p).toFun y - _
            rw [H1Function.neg_toFun, H1Function.neg_toFun]
            change z.toH1Function.toFun y + -q.toH1Function.toFun y =
              v.toFun y + -p.toFun y - _
            rw [e1, e2]
            ring
      obtain ⟨v1, hv1f, hv1, z1, hz1⟩ := hpm 1 (Or.inl rfl)
      obtain ⟨v2, hv2f, hv2, z2, hz2⟩ := hpm (-1) (Or.inr rfl)
      have hdat : ∀ (T : Mat d) (c : ℝ), T = osaT M i (k - 1) ω + c • Γ → ∀ y : Vec d,
          vecDot (matVecMul (1 + T) ξ) y = vecDot ζ y + c * vecDot (matVecMul Γ ξ) y := by
        intro T c hT y
        have h : matVecMul (1 + T) ξ = ζ + c • matVecMul Γ ξ := by
          rw [hT, hζ, ← add_assoc]
          exact (Matrix.add_mulVec _ _ _).trans (congrArg _ (Matrix.smul_mulVec _ _ _))
        rw [h]
        simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      refine ⟨v, v1, v2, ⟨hv, z, hz⟩, ⟨hv1, z1, ?_⟩, ⟨hv2, z2, ?_⟩, fun hF ↦ ?_⟩
      · refine hz1.trans (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [hdat (osaT M i k ω) 1 (by rw [one_smul]; exact hΓ1)]
      · refine hz2.trans (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [hdat (osaT M i k (osaNeg k ω)) (-1)
          (by rw [neg_one_smul, ← sub_eq_add_neg]; exact hΓ2)]
      · have h0' : hF.toLp _ = 0 := by
          refine Lp.ext ?_
          filter_upwards [hF.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (volume.restrict (cube (latticePt n i.1.2) L'))] with y e1 e2
          rw [e1, e2, hv1f, hv2f, Pi.zero_apply]
          ring
        have hn : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
        rw [h0', map_zero, hn]
        exact hB0
  obtain ⟨v0, v1, v2, ⟨hv0, hv0bc⟩, ⟨hv1, hv1bc⟩, ⟨hv2, hv2bc⟩, hvS⟩ := hchild
  have e0 := osaG_apply M hs i (k - 1) ω ξ hu0 hu0bc hv0 hv0bc
  have e1 := osaG_apply M hs i k ω ξ hu1 hu1bc hv1 hv1bc
  have e2 := osaG_apply M hs i k (osaNeg k ω) ξ hu2 hu2bc hv2 hv2bc
  have hsub1 := Measure.restrict_mono (μ := volume) ((osa_sub₁ hs i).trans (osa_sub₂ hs i))
    le_rfl
  have hsub2 := Measure.restrict_mono (μ := volume) (osa_sub₁ hs i) le_rfl
  have hU : MemLp (fun y ↦ u1.toFun y + u2.toFun y - 2 * u0.toFun y) 2
      (volume.restrict (cube (latticePt n i.1.2) L')) :=
    ((u1.memL2.mono_measure hsub1).add (u2.memL2.mono_measure hsub1)).sub
      ((u0.memL2.mono_measure hsub1).const_mul 2)
  have hV : MemLp (fun y ↦ v1.toFun y + v2.toFun y - 2 * v0.toFun y) 2
      (volume.restrict (cube (latticePt n i.1.2) L')) :=
    ((v1.memL2.mono_measure hsub2).add (v2.memL2.mono_measure hsub2)).sub
      ((v0.memL2.mono_measure hsub2).const_mul 2)
  have hUB : vecNorm (S (hU.toLp _)) ≤ B := by
    refine hstep 0 hkm ![u0, u1, u2] (fun e ↦ ?_) (fun e ↦ ?_) hU
    · have h : ∀ e : Fin 3, osaEta M L m k ω e 0 =
          ![(coeffField M.nu (k - 1) ω).toFun, (coeffField M.nu k ω).toFun,
            (coeffField M.nu k (osaNeg k ω)).toFun] e := fun e ↦ by
        have h1 : min m k = k := min_eq_right hkm
        have h0 : min m (k - 1) = k - 1 := min_eq_right (by omega)
        fin_cases e
        · change (coeffField M.nu (min m (k - 1)) ω).toFun = _
          rw [h0]
          rfl
        · change (coeffField M.nu (min m k) ω).toFun = _
          rw [h1]
          rfl
        · change (coeffField M.nu (min m k) (osaNeg k ω)).toFun = _
          rw [h1]
          rfl
      rw [h]
      fin_cases e
      exacts [hu0, hu1, hu2]
    · fin_cases e
      exacts [hu0bc, hu1bc, hu2bc]
  have hsplit : (osa_memLp_sub hs i u1 v1).toLp _ + (osa_memLp_sub hs i u2 v2).toLp _ -
      (2 : ℝ) • (osa_memLp_sub hs i u0 v0).toLp _ = hU.toLp _ - hV.toLp _ := by
    refine Lp.ext ?_
    set F1 := (osa_memLp_sub hs i u1 v1).toLp _ with hF1
    set F2 := (osa_memLp_sub hs i u2 v2).toLp _ with hF2
    set F0 := (osa_memLp_sub hs i u0 v0).toLp _ with hF0
    filter_upwards [Lp.coeFn_sub (F1 + F2) ((2 : ℝ) • F0), Lp.coeFn_add F1 F2,
      Lp.coeFn_smul (2 : ℝ) F0, Lp.coeFn_sub (hU.toLp _) (hV.toLp _), hU.coeFn_toLp,
      hV.coeFn_toLp, (osa_memLp_sub hs i u1 v1).coeFn_toLp,
      (osa_memLp_sub hs i u2 v2).coeFn_toLp, (osa_memLp_sub hs i u0 v0).coeFn_toLp]
      with y a1 a2 a3 a4 a5 a6 a7 a8 a9
    rw [a1, a4, Pi.sub_apply, Pi.sub_apply, a2, a3, Pi.add_apply, Pi.smul_apply, a5, a6,
      hF1, hF2, hF0, a7, a8, a9, smul_eq_mul]
    ring
  have hfin : matVecMul (osaG M hs i k ω + osaG M hs i k (osaNeg k ω) -
      (2 : ℝ) • osaG M hs i (k - 1) ω) ξ = S (hU.toLp _) - S (hV.toLp _) := by
    have hm : matVecMul (osaG M hs i k ω + osaG M hs i k (osaNeg k ω) -
        (2 : ℝ) • osaG M hs i (k - 1) ω) ξ =
        matVecMul (osaG M hs i k ω) ξ + matVecMul (osaG M hs i k (osaNeg k ω)) ξ -
          (2 : ℝ) • matVecMul (osaG M hs i (k - 1) ω) ξ :=
      (Matrix.sub_mulVec _ _ _).trans (congrArg₂ (· - ·) (Matrix.add_mulVec _ _ _)
        (Matrix.smul_mulVec _ _ _))
    rw [hm, e0, e1, e2, ← map_sub, ← hsplit, map_sub, map_add, map_smul]
    rfl
  have htri : ∀ p q : Vec d, vecNorm (p - q) ≤ vecNorm p + vecNorm q := fun p q ↦
    norm_sub_le (WithLp.toLp 2 p) (WithLp.toLp 2 q)
  rw [hfin]
  refine (htri _ _).trans ((add_le_add hUB (hvS hV)).trans_eq ?_)
  rw [hB]
  ring

end AnomalousScaling.FirstOrder
