module

public import AnomalousScaling.Weighted.TransferB.Dilution
public import AnomalousScaling.Weighted.TransferB.Shells
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Sigma
public import AnomalousScaling.Prelim.Defs.Response
import AnomalousScaling.Weighted.TransferB.BadPrelim
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Weighted.TransferB.Near
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-!
# Transfer of canonical errors, part (c): the inequalities at a sample point

AZ `sections/08-weighted.tex:453-461`: `X_{v,l} ≤ 𝔈^{cor,1/32}_v(𝔯)`, and for `l - h ≤ i < l`
`X_{v,i} ≤ u_i + G_i 𝔈^{pl,1/32}_v(𝔯)` with `u_i = C (F_Q + ε_i)`, `G_i = C (1 + ε_i)`, where
`Q = z + □_i`, `F_Q` is the sum over the subcubes of `Q` which do not meet `N_{ρ₂}(v)` and
`ε_i = ψ_i + ϑ_h`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The zero field belongs to every `𝒦_V(r)`. -/
private theorem transferB_zero_mem_perturbations (V : Window d) (γ r : ℝ) :
    (fun _ ↦ 0 : Vec d → Mat d) ∈ V.perturbations γ r := by
  refine ⟨fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ by simp [matTranspose], ?_⟩
  have h0 : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
    le_antisymm Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le
      (ShellField.matrixDerivativeNorm_nonneg _)
  have e : ∀ x : Vec d, fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d)) x = 0 := fun x ↦
    fderiv_const_apply _
  unfold Window.radius
  simp only [e, sub_self]
  erw [h0]
  simp

/-- `X_{v,l} ≤ 𝔈^{cor,1/32}_v(𝔯)`. -/
theorem badError_top_le_canonicalError [NeZero d] {ν : ℝ} (hν : 0 < ν) (γ : ℝ) {σbar : ℤ → ℝ}
    (v : Window d) (hσ : 0 < σbar v.scale) (h : ℕ) (cv : ℤ) (r : ℝ)
    (ω : ℤ → ShellField d) :
    ENNReal.ofReal (badError ν σbar h v (v.scale + h) ω) ≤
      canonicalError ν γ σbar v cv .cor (1 / 32) r ω := by
  have ha : IsUniformlyElliptic (rotCube (v.rot : Mat d) v.centre v.scale)
      (coeffField ν v.scale ω).toFun :=
    coeffField_isUniformlyElliptic hν v.scale ω
      (rotCube_isDomain v.rot.2 v.centre v.scale).2.1
  have h32 : (0 : ℝ) < 1 / 32 := by norm_num
  have e : canonicalError ν γ σbar v cv .cor (1 / 32) r ω =
      (∑' n : ℕ, transferWeight (1 / 32) n *
        canonicalLevel ν γ σbar v cv .cor r (v.scale - n) ω) ^ (1 / 2 : ℝ) := by
    unfold canonicalError
    rw [← ENNReal.tsum_mul_left]
    refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
    have h1 : 0 ≤ 1 - (3 : ℝ) ^ (-(2 * (1 / 32 : ℝ))) :=
      sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    rw [show Flavor.cor.top v.scale = v.scale from rfl, sub_sub_cancel, Int.cast_natCast,
      transferWeight, ← mul_assoc, ← ENNReal.ofReal_mul h1]
  rw [badError_top, e]
  refine (ofReal_homogErrorS_eq_tsum v.rot.2 ha h32 hσ).trans_le ?_
  refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦
    mul_le_mul_right (iSup₂_le fun Q hQ ↦ ?_) _) (by norm_num)
  obtain ⟨z, hz, rfl⟩ := hQ
  have hx : v.centre + (3 : ℝ) ^ (v.scale - n) • (fun i ↦ (z i : ℝ)) ∈
      v.family .cor (v.scale - n) := ⟨sub_le_self _ (Int.natCast_nonneg n), z, hz, rfl⟩
  refine le_iSup₂_of_le _ hx (le_iSup₂_of_le _ (transferB_zero_mem_perturbations v γ r)
    (le_of_eq ?_))
  have h0 : ∀ S : Set (Vec d), volumeAverageMat S (fun _ ↦ 0 : Vec d → Mat d) = 0 := fun S ↦ by
    ext i j
    change volumeAverage S (fun _ ↦ (0 : ℝ)) = 0
    simp [volumeAverage]
  have h1 : ∀ S : Set (Vec d), volumeAverageMat S
      (fun y ↦ coeffField ν v.scale ω y - coeffField ν v.scale ω y) = 0 := fun S ↦ by
    simp only [sub_self]
    exact h0 S
  congr 2
  funext y
  change (coeffField ν v.scale ω y : Mat d) = (coeffField ν v.scale ω y -
    volumeAverageMat v.bigCube
      (fun y ↦ coeffField ν v.scale ω y - coeffField ν v.scale ω y)) +
    (0 - volumeAverageMat v.bigCube (fun _ ↦ 0 : Vec d → Mat d))
  rw [h0, h1, sub_zero, sub_zero, add_zero]

/-- `F_Q`: the weighted sum over the subcubes of `Q = z + □_i` which do not meet `N_{ρ₂}(v)`, for
the field `a_l - (k_l - k_i)_Q`, to the power one half. -/
@[expose] noncomputable def transferBadFar (ν σ : ℝ) (v : Window d) (i l : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (∑' n : ℕ, transferWeight (1 / 32) n *
      ⨆ Q ∈ triadicSubcubes (v.rot : Mat d) v.centre i (i - n),
        ⨆ _ : Disjoint Q (v.nbhd (rho2 d)), ENNReal.ofReal (coarseJ Q
          (fun y ↦ coeffField ν l ω y - volumeAverageMat (rotCube (v.rot : Mat d) v.centre i)
            (shellBand ω i l)) σ)) ^ (1 / 2 : ℝ)

private theorem transferB_sum_disjoint_le (w : ℕ → ℝ≥0∞) (T : ℕ → Set (Set (Vec d)))
    (N : Set (Vec d)) (f : Set (Vec d) → ℝ≥0∞) :
    (∑' n, w n * ⨆ Q ∈ T n, ⨆ _ : Disjoint Q N, f Q) ^ (1 / 2 : ℝ) ≤
      (∑' n, w n * ⨆ Q ∈ T n, f Q) ^ (1 / 2 : ℝ) := by
  have h1 : ∀ n, (⨆ Q ∈ T n, ⨆ _ : Disjoint Q N, f Q) ≤ ⨆ Q ∈ T n, f Q := fun n ↦
    iSup₂_le fun Q hQ ↦ iSup_le fun _ ↦ le_iSup₂ (f := fun Q (_ : Q ∈ T n) ↦ f Q) Q hQ
  have h2 : (∑' n, w n * ⨆ Q ∈ T n, ⨆ _ : Disjoint Q N, f Q) ≤ ∑' n, w n * ⨆ Q ∈ T n, f Q :=
    ENNReal.tsum_le_tsum fun n ↦ mul_le_mul' le_rfl (h1 n)
  exact ENNReal.rpow_le_rpow h2 (one_half_pos (α := ℝ)).le

private theorem transferB_opNorm_le [NeZero d] (H : Mat d) :
    matrixOperatorNorm H ≤ (d : ℝ) ^ 2 * ‖H‖ := by
  refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry
    _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ ‖H‖) fun p _ ↦ ?_).trans_eq ?_
  · exact (norm_le_pi_norm (H p.1) p.2).trans (norm_le_pi_norm H p.1)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, sq]

/-- **`l.wt.transfer`(c), at a sample point** (`08:455-461`), for `l - h ≤ i < l`, `l = c + h`. -/
theorem exists_transferBad_pointwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C Cψ Cθ γσ : ℝ, 0 < C ∧ 0 < Cψ ∧ 0 < Cθ ∧ 0 < γσ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γσ →
      ∀ h : ℕ, 1 ≤ h → |Real.log M.gamma| ≤ 2 * h → (3 : ℝ) ^ (M.gamma * (h : ℝ)) ≤ 2 →
      ∀ (v : Window d) (i : ℤ), v.scale ≤ i → i < v.scale + h → ∀ (r : ℝ)
        (ω : ℤ → ShellField d),
        let σ : ℤ → ℝ := fun l ↦ (Annealed.sigmaBar M l : ℝ)
        let X := badError M.nu σ h v i ω
        let far := transferBadFar M.nu (σ i) v i (v.scale + h) ω
        let ε := Cθ * (M.gamma * (h : ℝ) ^ 2) + Cψ * Real.sqrt M.gamma *
          (transferShellSum M.gamma v.scale (v.scale + h) v.bigCube ω +
            transferShellSum M.gamma i (v.scale + h) (rotCube (v.rot : Mat d) v.centre i) ω)
        far ≤ ENNReal.ofReal X ∧
          ENNReal.ofReal X ≤ ENNReal.ofReal (C * (far.toReal + ε)) +
            ENNReal.ofReal (C * (1 + ε)) *
              canonicalError M.nu M.gamma σ v (v.scale + h) .pl (1 / 32) r ω := by
  obtain ⟨Cσ, γσ, hCσ, hγσ, hsig⟩ := sigmaBar_root_bounds d hcstar
  obtain ⟨Ct, hCt, htop⟩ := exists_transfer_top_cube d hd
  set b := (Real.sqrt cstar)⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 (Real.sqrt_pos.2 hcstar)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  have hCt0 : (0 : ℝ) < (Ct : ℝ) := by exact_mod_cast zero_lt_one.trans_le hCt
  refine ⟨Ct, (d : ℝ) ^ 2 * (4 * b), 10 * Cσ, γσ, hCt0,
    mul_pos (pow_pos hd0 2) (by positivity), mul_pos (by norm_num) (zero_lt_one.trans_le hCσ),
    hγσ, ?_⟩
  intro M hMc hMγ h hh hlog h3γ v i hvi hil r ω σ X far ε
  set l := v.scale + (h : ℤ) with hl
  set Q := rotCube (v.rot : Mat d) v.centre i with hQ
  set S := transferShellSum M.gamma v.scale l v.bigCube ω with hS
  set SQ := transferShellSum M.gamma i l Q ω with hSQ
  have hS0 : 0 ≤ S := transferShellSum_nonneg _ _ _ _ _
  have hSQ0 : 0 ≤ SQ := transferShellSum_nonneg _ _ _ _ _
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hσ : ∀ k, 0 < σ k := fun k ↦ (Annealed.sigmaBar M k).2
  have hε0 : 0 ≤ ε := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hCσ))
      (mul_nonneg hγ0.le (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (Real.sqrt_nonneg _))
      (add_nonneg hS0 hSQ0))
  have hQd := rotCube_isDomain v.rot.2 v.centre i
  have hQo : IsOpen Q := (isOpenBoundedConvexDomain_rotCube v.rot.2 _ _).1
  have hQvol : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos (hQo.measure_pos volume hQd.2.2).ne' hQd.2.1.measure_lt_top.ne
  have hGd := rotCube_isDomain v.rot.2 v.centre (v.scale + cG d)
  have hGo : IsOpen v.bigCube := (isOpenBoundedConvexDomain_rotCube v.rot.2 _ _).1
  have hGvol : 0 < (volume v.bigCube).toReal :=
    ENNReal.toReal_pos (hGo.measure_pos volume hGd.2.2).ne' hGd.2.1.measure_lt_top.ne
  have hcl : v.scale ≤ l := le_add_of_nonneg_right (Int.natCast_nonneg h)
  set Δ := volumeAverageMat v.bigCube (shellBand ω v.scale l) with hΔ
  set A := volumeAverageMat Q (shellBand ω i l) with hA
  set a : CoeffField d := fun y ↦ coeffField M.nu l ω y - A with ha
  have hc := continuous_symm_subtractedField M.nu l i hQo.measurableSet ω
  have hell : IsUniformlyElliptic Q a :=
    isUniformlyElliptic_rotCube_of_continuousOn v.rot.2 M.nu_pos hc.1.continuousOn
      fun y _ ↦ hc.2 y
  -- the error as a weighted sum
  have hX : ENNReal.ofReal X = (∑' n : ℕ, transferWeight (1 / 32) n *
      ⨆ Q' ∈ triadicSubcubes (v.rot : Mat d) v.centre i (i - n),
        ENNReal.ofReal (coarseJ Q' a (σ i))) ^ (1 / 2 : ℝ) := by
    have e : X = homogErrorS (1 / 32) v.rot v.centre i a (σ i) := by
      refine (badError_of_lt M.nu σ (v := v) (h := h) hil ω).trans ?_
      have e1 : (fun z ↦ (coeffField M.nu l ω z - coeffField M.nu i ω z : Mat d)) =
          shellBand ω i l := funext fun y ↦ by
        rw [coeffField_eq_add_shellBand M.nu ω i l y, add_sub_cancel_left]
      rw [← hl, e1]
    rw [e]
    exact ofReal_homogErrorS_eq_tsum v.rot.2 hell (by norm_num) (hσ i)
  have hfar : far ≤ ENNReal.ofReal X := by
    rw [hX]
    exact transferB_sum_disjoint_le _ _ _ _
  refine ⟨hfar, ?_⟩
  have hfar' : ENNReal.ofReal far.toReal = far :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfar)
  -- the comparators and the constant matrix
  have hboundc := hsig M hMc hMγ v.scale i hvi
  have hboundl := hsig M hMc hMγ v.scale l hcl
  have hσc0 : 0 < σ v.scale := hσ _
  have hg0 : (0 : ℝ) < (3 : ℝ) ^ (M.gamma * (l : ℝ)) := Real.rpow_pos_of_pos three_pos _
  have hband : ∀ j : ℤ, ∀ k ∈ Finset.Ioc j l,
      (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ (3 : ℝ) ^ (M.gamma * (l : ℝ)) := fun j k hk ↦
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Int.cast_le.2 (Finset.mem_Ioc.1 hk).2) hγ0.le)
  have hΔn : ‖Δ‖ ≤ (3 : ℝ) ^ (M.gamma * (l : ℝ)) * S :=
    norm_volumeAverageMat_shellBand_le M.gamma hcl hGd.2.1 hGvol ω (hband _)
  have hAn : ‖A‖ ≤ (3 : ℝ) ^ (M.gamma * (l : ℝ)) * SQ :=
    norm_volumeAverageMat_shellBand_le M.gamma hil.le hQd.2.1 hQvol ω (hband _)
  have hHn : ‖Δ - A‖ ≤ (3 : ℝ) ^ (M.gamma * (l : ℝ)) * (S + SQ) := by
    refine (norm_sub_le _ _).trans ((add_le_add hΔn hAn).trans_eq ?_)
    ring
  have hσg : (σ v.scale)⁻¹ * (3 : ℝ) ^ (M.gamma * (l : ℝ)) ≤ 4 * b * Real.sqrt M.gamma := by
    have h1 : (σ v.scale)⁻¹ * (3 : ℝ) ^ (M.gamma * (v.scale : ℝ)) ≤
        2 * b * Real.sqrt M.gamma := hboundl.1
    have e : (3 : ℝ) ^ (M.gamma * (l : ℝ)) =
        (3 : ℝ) ^ (M.gamma * (h : ℝ)) * (3 : ℝ) ^ (M.gamma * (v.scale : ℝ)) := by
      rw [← Real.rpow_add three_pos, hl]
      push_cast
      ring_nf
    have h2 : (3 : ℝ) ^ (M.gamma * (l : ℝ)) ≤ 2 * (3 : ℝ) ^ (M.gamma * (v.scale : ℝ)) := by
      rw [e]
      exact mul_le_mul_of_nonneg_right h3γ (Real.rpow_nonneg zero_le_three _)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hσc0.le)
    linear_combination h3 + (2 : ℝ) * h1
  have hψ : (σ v.scale)⁻¹ * matrixOperatorNorm (Δ - A) ≤
      (d : ℝ) ^ 2 * (4 * b) * Real.sqrt M.gamma * (S + SQ) := by
    refine (mul_le_mul_of_nonneg_left ((transferB_opNorm_le _).trans
      (mul_le_mul_of_nonneg_left hHn (sq_nonneg _))) (inv_nonneg.2 hσc0.le)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hσg
      (mul_nonneg (sq_nonneg (d : ℝ)) (add_nonneg hS0 hSQ0))
    linear_combination h1
  have hθ : |σ i / σ v.scale - 1| ≤ 10 * Cσ * (M.gamma * (h : ℝ) ^ 2) := by
    refine (le_add_of_nonneg_right (abs_nonneg (σ v.scale / σ i - 1))).trans
      (hboundc.2.2.2.trans ?_)
    have h1h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hic : (i : ℝ) - (v.scale : ℝ) ≤ (h : ℝ) := by
      have : i - v.scale ≤ (h : ℤ) := by lia
      exact_mod_cast this
    have hic0 : (0 : ℝ) ≤ (i : ℝ) - (v.scale : ℝ) := sub_nonneg.2 (Int.cast_le.2 hvi)
    have h1 : (i : ℝ) - (v.scale : ℝ) + |Real.log M.gamma| ^ 2 ≤ 5 * (h : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      have h3 : (h : ℝ) ≤ (h : ℝ) ^ 2 := le_self_pow₀ h1h two_ne_zero
      linear_combination h2 + h3 + hic
    have hpow : (3 : ℝ) ^ (M.gamma * ((i : ℝ) - (v.scale : ℝ))) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hic hγ0.le)).trans h3γ
    have hC0 : 0 ≤ Cσ * M.gamma := mul_nonneg (zero_le_one.trans hCσ) hγ0.le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0) hpow
      (Real.rpow_nonneg zero_le_three _)
      (mul_nonneg hC0 (mul_nonneg (by norm_num) (sq_nonneg _)))).trans_eq ?_
    ring
  have hΔs : matTranspose Δ = -Δ :=
    matTranspose_volumeAverageMat_of_skew hGo.measurableSet
      fun x _ ↦ matTranspose_shellBand ω v.scale l x
  have hAs : matTranspose A = -A :=
    matTranspose_volumeAverageMat_of_skew hQo.measurableSet
      fun x _ ↦ matTranspose_shellBand ω i l x
  have hHs : matTranspose (Δ - A) = -(Δ - A) := by
    simp only [matTranspose] at hΔs hAs ⊢
    rw [Matrix.transpose_sub, hΔs, hAs]
    abel
  -- the top cube `Q`
  have hmain := htop M.nu M.gamma σ v l M.nu_pos hσc0 v.centre i hvi v.centre_mem (1 / 32)
    (by norm_num) (by norm_num) (σ i) (hσ i) hboundc.2.1 (ι := Unit) (fun _ ↦ a)
    (fun _ ↦ hell) (fun k _ Q' _ ↦ by rw [iSup_const]; exact ENNReal.ofReal_ne_top) r ε ω hε0
    (fun _ ↦ by
      refine ⟨_, transferB_zero_mem_perturbations v M.gamma r, Δ - A, hHs,
        add_le_add hθ hψ, funext fun y ↦ ?_⟩
      have h0 : volumeAverageMat v.bigCube (fun _ ↦ 0 : Vec d → Mat d) = 0 := by
        ext j k
        change volumeAverage v.bigCube (fun _ ↦ (0 : ℝ)) = 0
        simp [volumeAverage]
      change (coeffField M.nu l ω y : Mat d) - A = canonicalField M.nu v l .pl ω y +
        (0 - volumeAverageMat v.bigCube (fun _ ↦ 0 : Vec d → Mat d)) + (Δ - A)
      rw [h0, canonicalField_pl_eq, ← hΔ, sub_zero, add_zero]
      abel)
  simp only [iSup_const] at hmain
  rw [← hX] at hmain
  change ENNReal.ofReal X ≤ (Ct : ℝ≥0∞) * (far +
    ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 32 : ℝ) * ((i : ℝ) - v.scale))) *
      (ENNReal.ofReal (1 + ε) * canonicalError M.nu M.gamma σ v l .pl (1 / 32) r ω +
        ENNReal.ofReal ε)) at hmain
  have h3 : ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 32 : ℝ) * ((i : ℝ) - v.scale))) ≤ 1 := by
    refine ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sub_nonneg.2 (Int.cast_le.2 hvi))
  refine (hmain.trans (mul_le_mul_right (add_le_add le_rfl
    (mul_le_of_le_one_left' h3)) _)).trans_eq ?_
  rw [ENNReal.ofReal_mul hCt0.le, ENNReal.ofReal_mul hCt0.le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg hε0, hfar', ENNReal.ofReal_coe_nnreal]
  ring

end AnomalousScaling.Weighted
