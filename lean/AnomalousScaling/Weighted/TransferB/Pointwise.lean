module

public import AnomalousScaling.Weighted.TransferB.Dilution
public import AnomalousScaling.Weighted.TransferB.Shells
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Sigma
public import AnomalousScaling.Prelim.Defs.Response
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Weighted.TransferB.Near
import AnomalousScaling.Weighted.TransferB.TopCubes
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Weighted.TransferA.Subdivision
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration

/-!
# Transfer of canonical errors, part (b): the inequality at a sample point

AZ `sections/08-weighted.tex:427-443`: `𝔈^{◇,s}_w(𝔯) ≤ u + 3^{-sh} G 𝔈^{pl,s}_v(𝔯')`, with
`u = C Σ F_{W'} + C 3^{-sh} ε`, `G = C (1 + ε)`, where `F_{W'}` is the sum over the cubes of the
top cube `W'` which do not meet `N_{ρ₂}(v)` and `ε = ψ + ϑ_h`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `F_{W'}`: the weighted sum over the cubes of the top cube with centre `y` which do not meet
`N`, to the power one half. -/
@[expose] noncomputable def transferFar (ν γ σ : ℝ) (w : Window d) (cW : ℤ) (F : Flavor)
    (s r : ℝ) (N : Set (Vec d)) (y : Vec d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (∑' n : ℕ, transferWeight s n *
      ⨆ Q ∈ triadicSubcubes (w.rot : Mat d) y (F.top w.scale) (F.top w.scale - n),
        ⨆ _ : Disjoint Q N, ⨆ K : w.perturbations γ r, ENNReal.ofReal (coarseJ Q
          (fun z ↦ canonicalField ν w cW F ω z + (K.1 z - volumeAverageMat w.bigCube K.1)) σ)) ^
    (1 / 2 : ℝ)

private theorem transferB_canonicalError_eq (ν γ : ℝ) (σbar : ℤ → ℝ) (w : Window d) (cW : ℤ)
    (F : Flavor) (s r : ℝ) (ω : ℤ → ShellField d) :
    canonicalError ν γ σbar w cW F s r ω =
      ENNReal.ofReal ((3 : ℝ) ^ (-s * ((w.scale : ℝ) - F.top w.scale))) *
        (∑' n : ℕ, transferWeight s n *
          canonicalLevel ν γ σbar w cW F r (F.top w.scale - n) ω) ^ (1 / 2 : ℝ) := by
  set a : ℝ := (3 : ℝ) ^ (-s * ((w.scale : ℝ) - F.top w.scale)) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg zero_le_three _
  have hsq : ENNReal.ofReal a = ENNReal.ofReal (a ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ha0]
  rw [hsq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.tsum_mul_left]
  unfold canonicalError
  rw [← ENNReal.tsum_mul_left]
  refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
  have hexp : (3 : ℝ) ^ (-(2 * s) * ((w.scale - (F.top w.scale - n) : ℤ) : ℝ)) =
      a ^ 2 * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) := by
    rw [ha, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul zero_le_three,
      ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  rw [hexp, transferWeight, ← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (1 - _)),
    ENNReal.ofReal_mul (sq_nonneg _), mul_comm (1 - _),
    ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
  ring

private theorem transferB_sqrt_sum_le {ι : Type*} (T : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ T, f i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ T, f i ^ (1 / 2 : ℝ) :=
  Finset.le_sum_of_subadditive (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ))
    (ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
    (fun a b ↦ ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)) T f

/-- The constant matrix `H_𝐊` and the comparators (`08:435-439`). -/
private theorem transferB_nearData (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Cψ Cθ γσ : ℝ, 0 < Cψ ∧ 0 < Cθ ∧ 0 < γσ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γσ → PointRangeDependence M →
      ∀ h : ℕ, 1 ≤ h → |Real.log M.gamma| ≤ 2 * h → (3 : ℝ) ^ (M.gamma * (h : ℝ)) ≤ 2 →
      rhoC d + 3 ≤ (3 : ℝ) ^ h → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ z ∈ cellIndex d 0 h, ∀ (F : Flavor) (r r' : ℝ), 0 ≤ r → ∀ ω : ℤ → ShellField d,
      shellRatio M.gamma h * (r + windowShellSum M.gamma (F.cutoff w.scale cW) w ω) ≤ r' →
      (Annealed.sigmaBar M (childWindow h w z).scale : ℝ) ≤
          2 * (Annealed.sigmaBar M w.scale : ℝ) ∧
      ∀ K ∈ w.perturbations M.gamma r,
        ∃ K' ∈ (childWindow h w z).perturbations M.gamma r', ∃ H : Mat d, matTranspose H = -H ∧
          |(Annealed.sigmaBar M w.scale : ℝ) /
                (Annealed.sigmaBar M (childWindow h w z).scale : ℝ) - 1| +
              (Annealed.sigmaBar M (childWindow h w z).scale : ℝ)⁻¹ * matrixOperatorNorm H ≤
            Cθ * (M.gamma * (h : ℝ) ^ 2) + Cψ * Real.sqrt M.gamma *
              (r + windowShellSum M.gamma (F.cutoff w.scale cW) w ω +
                transferShellSum M.gamma (childWindow h w z).scale w.scale
                  (childWindow h w z).bigCube ω) ∧
          (fun x ↦ canonicalField M.nu w cW F ω x + (K x - volumeAverageMat w.bigCube K)) =
            fun x ↦ canonicalField M.nu (childWindow h w z) w.scale .pl ω x +
              (K' x - volumeAverageMat (childWindow h w z).bigCube K') + H := by
  obtain ⟨Cσ, γσ, hCσ, hγσ, hsig⟩ := sigmaBar_root_bounds d hcstar
  obtain ⟨Cm, hCm, hmean⟩ := exists_norm_average_sub_le d
  set b := (Real.sqrt cstar)⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 (Real.sqrt_pos.2 hcstar)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  refine ⟨(d : ℝ) ^ 2 * (4 * b) * (Cm + 1), 10 * Cσ, γσ,
    mul_pos (mul_pos (pow_pos hd0 2) (by positivity)) (by positivity),
    mul_pos (by norm_num) (zero_lt_one.trans_le hCσ), hγσ, ?_⟩
  intro M hMc hMγ hrange h hh hlog h3γ hh3 w cW hcW z hz F r r' hr ω hr'
  set v := childWindow h w z with hv
  have hvs : v.scale = w.scale - h := rfl
  have hcl : v.scale ≤ w.scale := by rw [hvs]; omega
  have hcast : (w.scale : ℝ) - (v.scale : ℝ) = (h : ℝ) := by
    rw [hvs]
    push_cast
    ring
  have hbounds := hsig M hMc hMγ v.scale w.scale hcl
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  set σc : ℝ := (Annealed.sigmaBar M v.scale : ℝ) with hσc
  set σl : ℝ := (Annealed.sigmaBar M w.scale : ℝ) with hσl
  have hσc0 : 0 < σc := (Annealed.sigmaBar M v.scale).2
  refine ⟨hbounds.2.1, fun K hK ↦ ?_⟩
  have htree := treeWindow_child_sigma M hrange (n := 0) (r := 0) (V := w) (cV := cW) hcW
    .root hh3 hz
  have hΩ : v.nbhd (rhoC d + 3) ⊆ w.nbhd (rhoC d + 3) := htree.2.2.1.trans htree.2.2.2.1
  set Z := windowShellSum M.gamma (F.cutoff w.scale cW) w ω with hZ
  have hZ0 : 0 ≤ Z := windowShellSum_nonneg _ _ _ _
  obtain ⟨K', hK', hfield⟩ := exists_canonicalField_add_eq M.nu M.gamma w hcW F hr ω hK
  have hGv : v.bigCube ⊆ w.bigCube := bigCube_childWindow_subset hz
  have hGwU : w.bigCube ⊆ w.nbhd (rhoC d + 3) := subset_closure.trans w.closure_bigCube_subset
  have hGvdom := rotCube_isDomain v.rot.2 v.centre (v.scale + cG d)
  have hGvo : IsOpen v.bigCube := (isOpenBoundedConvexDomain_rotCube v.rot.2 _ _).1
  have hGvvol : 0 < (volume v.bigCube).toReal :=
    ENNReal.toReal_pos (hGvo.measure_pos volume hGvdom.2.2).ne' hGvdom.2.1.measure_lt_top.ne
  have hGwm : MeasurableSet w.bigCube := (rotCube_isDomain w.rot.2 w.centre _).1.measurableSet
  have hK'v : K' ∈ v.perturbations M.gamma r' := by
    refine ⟨fun x hx ↦ hK'.1 x (hΩ hx), fun x hx ↦ hK'.2.1 x (hΩ hx), ?_⟩
    refine (radius_childWindow_le M.gamma h w z hΩ K').trans ?_
    refine (mul_le_mul_right hK'.2.2 _).trans ?_
    have hq0 : 0 ≤ shellRatio M.gamma h := Real.rpow_nonneg zero_le_three _
    rw [← ENNReal.ofReal_mul hq0]
    exact ENNReal.ofReal_le_ofReal hr'
  set Av := volumeAverageMat v.bigCube K' with hAv
  set Aw := volumeAverageMat w.bigCube K' with hAw
  set Δ := volumeAverageMat v.bigCube (shellBand ω v.scale w.scale) with hΔ
  have hAvs : matTranspose Av = -Av :=
    matTranspose_volumeAverageMat_of_skew hGvo.measurableSet
      fun x hx ↦ hK'.2.1 x (hGwU (hGv hx))
  have hAws : matTranspose Aw = -Aw :=
    matTranspose_volumeAverageMat_of_skew hGwm fun x hx ↦ hK'.2.1 x (hGwU hx)
  have hΔs : matTranspose Δ = -Δ :=
    matTranspose_volumeAverageMat_of_skew hGvo.measurableSet
      fun x _ ↦ matTranspose_shellBand ω v.scale w.scale x
  have hHs : matTranspose (Av - Aw + Δ) = -(Av - Aw + Δ) := by
    simp only [matTranspose] at hAvs hAws hΔs ⊢
    rw [Matrix.transpose_add, Matrix.transpose_sub, hAvs, hAws, hΔs]
    abel
  refine ⟨K', hK'v, Av - Aw + Δ, hHs, ?_, ?_⟩
  swap
  · rw [hfield]
    funext x
    have hx : (coeffField M.nu w.scale ω x : Mat d) =
        canonicalField M.nu v w.scale .pl ω x + Δ := by
      rw [canonicalField_pl_eq, sub_add_cancel]
    rw [hx]
    abel
  -- the size of `H`
  set S := transferShellSum M.gamma v.scale w.scale v.bigCube ω with hS
  have hS0 : 0 ≤ S := transferShellSum_nonneg _ _ _ _ _
  set g : ℝ := (3 : ℝ) ^ (M.gamma * (w.scale : ℝ)) with hg
  have hg0 : 0 < g := Real.rpow_pos_of_pos three_pos _
  have hAA : ‖Av - Aw‖ ≤ Cm * g * (r + Z) :=
    hmean M.gamma (r + Z) (add_nonneg hr hZ0) w K' hK' v.bigCube hGv hGvvol
  have hΔn : ‖Δ‖ ≤ g * S :=
    norm_volumeAverageMat_shellBand_le M.gamma hcl hGvdom.2.1 hGvvol ω fun k hk ↦
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (Int.cast_le.2 (Finset.mem_Ioc.1 hk).2) hγ0.le)
  have hH : ‖Av - Aw + Δ‖ ≤ (Cm + 1) * g * (r + Z + S) := by
    refine (norm_add_le _ _).trans ((add_le_add hAA hΔn).trans ?_)
    have h1 : 0 ≤ g * (r + Z) := mul_nonneg hg0.le (add_nonneg hr hZ0)
    have h2 : 0 ≤ Cm * (g * S) := mul_nonneg hCm.le (mul_nonneg hg0.le hS0)
    linear_combination h1 + h2
  have hop : matrixOperatorNorm (Av - Aw + Δ) ≤ (d : ℝ) ^ 2 * ‖Av - Aw + Δ‖ := by
    refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry
      _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ‖Av - Aw + Δ‖) fun p _ ↦ ?_).trans_eq ?_
    · exact (norm_le_pi_norm ((Av - Aw + Δ) p.1) p.2).trans
        (norm_le_pi_norm (Av - Aw + Δ) p.1)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, sq]
  set gc : ℝ := (3 : ℝ) ^ (M.gamma * (v.scale : ℝ)) with hgc
  have hggc : g ≤ 2 * gc := by
    have e : g = (3 : ℝ) ^ (M.gamma * (h : ℝ)) * gc := by
      rw [hg, hgc, ← Real.rpow_add three_pos, ← hcast]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right h3γ (Real.rpow_nonneg zero_le_three _)
  have hσg : σc⁻¹ * g ≤ 4 * b * Real.sqrt M.gamma := by
    have h1 : σc⁻¹ * gc ≤ 2 * b * Real.sqrt M.gamma := hbounds.1
    have h2 := mul_le_mul_of_nonneg_left hggc (inv_nonneg.2 hσc0.le)
    linear_combination h2 + (2 : ℝ) * h1
  have hsum0 : 0 ≤ r + Z + S := add_nonneg (add_nonneg hr hZ0) hS0
  have hψ : σc⁻¹ * matrixOperatorNorm (Av - Aw + Δ) ≤
      (d : ℝ) ^ 2 * (4 * b) * (Cm + 1) * Real.sqrt M.gamma * (r + Z + S) := by
    refine (mul_le_mul_of_nonneg_left (hop.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _)))
      (inv_nonneg.2 hσc0.le)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hσg
      (mul_nonneg (sq_nonneg (d : ℝ)) (mul_nonneg (add_nonneg hCm.le zero_le_one) hsum0))
    linear_combination h1
  have hθ : |σl / σc - 1| ≤ 10 * Cσ * (M.gamma * (h : ℝ) ^ 2) := by
    refine (le_add_of_nonneg_right (abs_nonneg (σc / σl - 1))).trans (hbounds.2.2.2.trans ?_)
    rw [hcast]
    have h1h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h1 : (h : ℝ) + |Real.log M.gamma| ^ 2 ≤ 5 * (h : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      have h3 : (h : ℝ) ≤ (h : ℝ) ^ 2 := le_self_pow₀ h1h two_ne_zero
      linear_combination h2 + h3
    have hC0 : 0 ≤ Cσ * M.gamma := mul_nonneg (zero_le_one.trans hCσ) hγ0.le
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0) h3γ
      (Real.rpow_nonneg zero_le_three _)
      (mul_nonneg hC0 (mul_nonneg (by norm_num) (sq_nonneg _)))).trans_eq ?_
    ring
  exact add_le_add hθ hψ

/-- **`l.wt.transfer`(b), at a sample point** (`08:427-443`). -/
theorem exists_transfer_pointwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ (C0 Cψ Cθ γσ : ℝ) (Nt : ℕ), 0 < C0 ∧ 0 < Cψ ∧ 0 < Cθ ∧ 0 < γσ ∧
      ∀ (w : Window d) (F : Flavor), ∃ T : Finset (Vec d), T.card ≤ Nt ∧
        (∀ y ∈ T, y ∈ w.family F (F.top w.scale)) ∧
        ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γσ → PointRangeDependence M →
        ∀ h : ℕ, 4 ≤ h → |Real.log M.gamma| ≤ 2 * h → (3 : ℝ) ^ (M.gamma * (h : ℝ)) ≤ 2 →
        rhoC d + 3 ≤ (3 : ℝ) ^ h → ∀ cW : ℤ, w.scale ≤ cW → ∀ z ∈ cellIndex d 0 h,
        ∀ (s r r' : ℝ), 0 < s → s ≤ 1 / 32 → 0 ≤ r → ∀ ω : ℤ → ShellField d,
        shellRatio M.gamma h * (r + windowShellSum M.gamma (F.cutoff w.scale cW) w ω) ≤ r' →
        let σ : ℤ → ℝ := fun l ↦ (Annealed.sigmaBar M l : ℝ)
        let E := canonicalError M.nu M.gamma σ w cW F s r ω
        let far := fun y ↦ transferFar M.nu M.gamma (σ w.scale) w cW F s r
          ((childWindow h w z).nbhd (rho2 d)) y ω
        let ε := Cθ * (M.gamma * (h : ℝ) ^ 2) + Cψ * Real.sqrt M.gamma *
          (r + windowShellSum M.gamma (F.cutoff w.scale cW) w ω +
            transferShellSum M.gamma (childWindow h w z).scale w.scale
              (childWindow h w z).bigCube ω)
        E ≠ ∞ ∧ (∀ y ∈ T, far y ≤ 3 * E) ∧
          E ≤ ENNReal.ofReal (C0 * (∑ y ∈ T, (far y).toReal +
                (3 : ℝ) ^ (-(s * (h : ℝ))) * ε)) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(s * (h : ℝ)))) * ENNReal.ofReal (C0 * (1 + ε)) *
              canonicalError M.nu M.gamma σ (childWindow h w z) w.scale .pl s r' ω := by
  obtain ⟨Cψ, Cθ, γσ, hCψ, hCθ, hγσ, hdata⟩ := transferB_nearData d hcstar
  obtain ⟨Ct, hCt, htop⟩ := exists_transfer_top_cube d hd
  obtain ⟨Nt, hcubes⟩ := exists_transfer_top_cubes d
  obtain ⟨Cdet, -, Ndet, hdet⟩ := canonicalError_le_poly d hd
  have hCt1 : (1 : ℝ) ≤ (Ct : ℝ) := by exact_mod_cast hCt
  set C0 : ℝ := 9 * (Ct : ℝ) * ((Nt : ℝ) + 1) with hC0
  have hC00 : 0 < C0 := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hCt1))
    (by positivity)
  refine ⟨C0, Cψ, Cθ, γσ, Nt, hC00, hCψ, hCθ, hγσ, fun w F ↦ ?_⟩
  obtain ⟨T, hTcard, hTfam, hTlat, hTcover⟩ := hcubes w F
  refine ⟨T, hTcard, hTfam, ?_⟩
  intro M hMc hMγ hrange h h4 hlog h3γ hh3 cW hcW z hz s r r' hs hs32 hr ω hr' σ E far ε
  set v := childWindow h w z with hv
  set t := F.top w.scale with ht
  have hvs : v.scale = w.scale - h := rfl
  have htl : w.scale - 2 ≤ t ∧ t ≤ w.scale + 2 := by
    rw [ht]
    cases F <;> simp only [Flavor.top] <;> omega
  have hσ : ∀ l, 0 < σ l := fun l ↦ (Annealed.sigmaBar M l).2
  have hZ0 := windowShellSum_nonneg M.gamma (F.cutoff w.scale cW) w ω
  have hε0 : 0 ≤ ε := add_nonneg
    (mul_nonneg hCθ.le (mul_nonneg M.shellPrefix.gamma_pos.le (sq_nonneg _)))
    (mul_nonneg (mul_nonneg hCψ.le (Real.sqrt_nonneg _))
      (add_nonneg (add_nonneg hr hZ0) (transferShellSum_nonneg _ _ _ _ _)))
  have hE : E ≠ ∞ := by
    obtain ⟨Td, -, -, hpoint⟩ := hdet M.nu M.nu_pos M.gamma σ w (hσ _) cW hcW F s r hs hs32 hr
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpoint ω _ _ le_rfl le_rfl)
  obtain ⟨hσσ, hnear⟩ := hdata M hMc hMγ hrange h (by omega) hlog h3γ hh3 w cW hcW z hz F r r' hr ω
    hr'
  -- the fields of the canonical error and their suprema
  set b : w.perturbations M.gamma r → CoeffField d := fun K x ↦
    canonicalField M.nu w cW F ω x + (K.1 x - volumeAverageMat w.bigCube K.1) with hb
  set S : Set (Vec d) → ℝ≥0∞ := fun Q ↦ ⨆ K, ENNReal.ofReal (coarseJ Q (b K) (σ w.scale))
    with hS
  have hlevel : ∀ k, canonicalLevel M.nu M.gamma σ w cW F r k ω =
      ⨆ x ∈ w.family F k, S (rotCube (w.rot : Mat d) x k) := fun k ↦
    iSup_congr fun x ↦ iSup_congr fun _ ↦
      (iSup_subtype'' (w.perturbations M.gamma r) fun K ↦ ENNReal.ofReal
        (coarseJ (rotCube (w.rot : Mat d) x k) (fun y ↦ canonicalField M.nu w cW F ω y +
          (K y - volumeAverageMat w.bigCube K)) (σ w.scale))).symm
  set M_ : Vec d → ℕ → ℝ≥0∞ := fun y n ↦
    ⨆ Q ∈ triadicSubcubes (w.rot : Mat d) y t (t - n), S Q with hM_
  set L : ℝ≥0∞ := ∑' n : ℕ, transferWeight s n *
    canonicalLevel M.nu M.gamma σ w cW F r (t - n) ω with hL
  set a : ℝ := (3 : ℝ) ^ (-s * ((w.scale : ℝ) - t)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos three_pos _
  have hEL : E = ENNReal.ofReal a * L ^ (1 / 2 : ℝ) :=
    transferB_canonicalError_eq M.nu M.gamma σ w cW F s r ω
  have h3s : ∀ e : ℝ, e ≤ 2 → (3 : ℝ) ^ (s * e) ≤ 3 := fun e he ↦ by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (y := s * e) (z := 1) ?_).trans_eq
      (Real.rpow_one 3)
    exact (mul_le_mul_of_nonneg_left he hs.le).trans (by linarith only [hs32])
  have htr : (t : ℝ) ≤ (w.scale : ℝ) + 2 ∧ (w.scale : ℝ) - 2 ≤ (t : ℝ) := by
    exact_mod_cast And.intro htl.2 htl.1
  have ha3 : a ≤ 3 := by
    rw [ha, neg_mul, ← mul_neg]
    exact h3s _ (by linarith only [htr.1])
  have hainv : a⁻¹ ≤ 3 := by
    rw [ha, ← Real.rpow_neg zero_le_three, neg_mul, neg_neg]
    exact h3s _ (by linarith only [htr.2])
  -- the subcubes of the top cubes are cubes of the family
  have hSlevel : ∀ y ∈ T, ∀ k ≤ t, ∀ Q ∈ triadicSubcubes (w.rot : Mat d) y t k,
      S Q ≤ canonicalLevel M.nu M.gamma σ w cW F r k ω := by
    rintro y hy k hk _ ⟨n, hn, rfl⟩
    rw [hlevel]
    exact le_iSup₂ (f := fun x (_ : x ∈ w.family F k) ↦ S (rotCube (w.rot : Mat d) x k)) _
      (family_subcube (hTfam y hy) hk hn)
  have hlevel_top : ∀ k ≤ t, canonicalLevel M.nu M.gamma σ w cW F r k ω ≠ ∞ := by
    intro k hk htop'
    have hn : t - ((t - k).toNat : ℤ) = k := by
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hk), sub_sub_cancel]
    have hwn : transferWeight s (t - k).toNat ≠ 0 := by
      refine (ENNReal.ofReal_pos.2 (mul_pos (sub_pos.2 ?_)
        (Real.rpow_pos_of_pos three_pos _))).ne'
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
    have hLtop : L = ∞ := by
      refine top_le_iff.1 (le_trans ?_ (ENNReal.le_tsum (t - k).toNat))
      rw [hn, htop', ENNReal.mul_top hwn]
    apply hE
    rw [hEL, hLtop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 ha0).ne']
  have hfin : ∀ y ∈ T, ∀ k ≤ t, ∀ Q ∈ triadicSubcubes (w.rot : Mat d) y t k, S Q ≠ ∞ :=
    fun y hy k hk Q hQ ↦ ne_top_of_le_ne_top (hlevel_top k hk) (hSlevel y hy k hk Q hQ)
  -- the far cubes
  have hfar : ∀ y ∈ T, far y ≤ 3 * E := by
    intro y hy
    have h1 : far y ≤ L ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _)
        (by norm_num)
      refine iSup₂_le fun Q hQ ↦ iSup_le fun _ ↦ ?_
      exact hSlevel y hy _ (sub_le_self _ (Int.natCast_nonneg n)) Q hQ
    have h2 : L ^ (1 / 2 : ℝ) = ENNReal.ofReal a⁻¹ * E := by
      rw [hEL, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), inv_mul_cancel₀ ha0.ne',
        ENNReal.ofReal_one, one_mul]
    refine h1.trans (h2.le.trans (mul_le_mul_left ?_ _))
    exact (ENNReal.ofReal_le_ofReal hainv).trans_eq (ENNReal.ofReal_ofNat 3)
  have hfartop : ∀ y ∈ T, far y ≠ ∞ := fun y hy ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hE) (hfar y hy)
  refine ⟨hE, hfar, ?_⟩
  -- one top cube at a time
  set Ev := canonicalError M.nu M.gamma σ v w.scale .pl s r' ω with hEv
  set q : ℝ := (3 : ℝ) ^ (-(s * (h : ℝ))) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_three _
  set Y : ℝ≥0∞ := ENNReal.ofReal (1 + ε) * Ev + ENNReal.ofReal ε with hY
  have hone : ∀ y ∈ T, (∑' n : ℕ, transferWeight s n * M_ y n) ^ (1 / 2 : ℝ) ≤
      (Ct : ℝ≥0∞) * (far y + ENNReal.ofReal (3 * q) * Y) := by
    intro y hy
    have hlat : ∃ n : Fin d → ℤ, y = (3 : ℝ) ^ (v.scale - 2) • fun i ↦ (n i : ℝ) := by
      obtain ⟨n, hn⟩ := hTlat y hy
      refine ⟨fun i ↦ 3 ^ h * n i, funext fun i ↦ ?_⟩
      have h1 : (3 : ℝ) ^ (w.scale - 2) = (3 : ℝ) ^ (v.scale - 2) * 3 ^ h := by
        rw [← zpow_natCast (3 : ℝ) h, ← zpow_add₀ three_ne_zero, hvs]
        congr 1
        ring
      have h2 := congrFun hn i
      simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
      push_cast
      rw [h2, h1]
      ring
    have hct : v.scale ≤ t := by
      rw [hvs]
      omega
    have hell : ∀ K, IsUniformlyElliptic (rotCube (v.rot : Mat d) y t) (b K) := fun K ↦ by
      have hA := continuous_symm_canonicalField M.nu w cW F ω
      exact isUniformlyElliptic_add_perturbation M.nu_pos w K.2 hA.1 hA.2 w.rot.2
        (w.closure_rotCube_family_subset (hTfam y hy))
    have hmain := htop M.nu M.gamma σ v w.scale M.nu_pos (hσ _) y t hct hlat s hs
      (hs32.trans (by norm_num)) (σ w.scale) (hσ _) hσσ b hell (hfin y hy) r' ε ω hε0
      (fun K ↦ by
        obtain ⟨K', hK', H, hH, hle, heq⟩ := hnear K.1 K.2
        exact ⟨K', hK', H, hH, hle, heq⟩)
    refine hmain.trans (mul_le_mul_right (add_le_add (le_refl (far y))
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) Y)) _)
    have htc : (h : ℝ) - 2 ≤ (t : ℝ) - v.scale := by
      have : (v.scale : ℝ) = (w.scale : ℝ) - h := by
        rw [hvs]
        push_cast
        ring
      linarith only [htr.2, this]
    calc (3 : ℝ) ^ (-s * ((t : ℝ) - v.scale))
        ≤ (3 : ℝ) ^ (s * 2 + -(s * (h : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := mul_le_mul_of_nonneg_left htc hs.le
          linear_combination this
      _ = (3 : ℝ) ^ (s * 2) * q := Real.rpow_add three_pos _ _
      _ ≤ 3 * q := mul_le_mul_of_nonneg_right (h3s 2 le_rfl) hq0
  have hLM : L ≤ ∑ y ∈ T, ∑' n : ℕ, transferWeight s n * M_ y n := by
    rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    rw [hlevel]
    refine iSup₂_le fun x hx ↦ ?_
    obtain ⟨y, hy, m, hm, hxy⟩ := hTcover _ x hx
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hy)
    exact le_iSup₂ (f := fun Q (_ : Q ∈ triadicSubcubes (w.rot : Mat d) y t (t - n)) ↦ S Q) _
      ⟨m, hm, by rw [hxy]⟩
  have hsum : L ^ (1 / 2 : ℝ) ≤
      (Ct : ℝ≥0∞) * (∑ y ∈ T, far y) + (Nt : ℝ≥0∞) * (Ct * (ENNReal.ofReal (3 * q) * Y)) := by
    refine (ENNReal.rpow_le_rpow hLM (by norm_num)).trans ((transferB_sqrt_sum_le T _).trans ?_)
    refine (Finset.sum_le_sum hone).trans ?_
    simp only [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 hTcard) _)
  have hfarsum : ∑ y ∈ T, far y = ENNReal.ofReal (∑ y ∈ T, (far y).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun y hy ↦ (ENNReal.ofReal_toReal (hfartop y hy)).symm
  have hC1 : (3 : ℝ≥0∞) * Ct ≤ ENNReal.ofReal C0 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul
      (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (Ct : ℝ) * (Nt : ℝ) := by positivity
    linear_combination 9 * h1 + 6 * (zero_le_one.trans hCt1)
  have hC2 : (3 : ℝ≥0∞) * ((Nt : ℝ≥0∞) * (Ct * ENNReal.ofReal (3 * q))) ≤
      ENNReal.ofReal C0 * ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_natCast Nt,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg Ct),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Nt), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hC00.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (Ct : ℝ) * q := mul_nonneg (zero_le_one.trans hCt1) hq0
    rw [hC0]
    linear_combination 9 * h1
  have hE3 : E ≤ 3 * L ^ (1 / 2 : ℝ) := by
    rw [hEL]
    exact mul_le_mul_left
      ((ENNReal.ofReal_le_ofReal ha3).trans_eq (ENNReal.ofReal_ofNat 3)) _
  refine hE3.trans ((mul_le_mul_right hsum _).trans ?_)
  have hfinal : ENNReal.ofReal (C0 * (∑ y ∈ T, (far y).toReal + q * ε)) +
        ENNReal.ofReal q * ENNReal.ofReal (C0 * (1 + ε)) * Ev =
      ENNReal.ofReal C0 * (∑ y ∈ T, far y) + ENNReal.ofReal C0 * ENNReal.ofReal q * Y := by
    rw [ENNReal.ofReal_mul hC00.le, ENNReal.ofReal_add
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (mul_nonneg hq0 hε0), ← hfarsum,
      ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul hC00.le, hY]
    ring
  rw [hfinal, mul_add, ← mul_assoc]
  refine add_le_add (mul_le_mul_left hC1 _) ?_
  have e : (3 : ℝ≥0∞) * ((Nt : ℝ≥0∞) * (Ct * (ENNReal.ofReal (3 * q) * Y))) =
      3 * ((Nt : ℝ≥0∞) * (Ct * ENNReal.ofReal (3 * q))) * Y := by ring
  rw [e]
  exact mul_le_mul_left hC2 _

end AnomalousScaling.Weighted
