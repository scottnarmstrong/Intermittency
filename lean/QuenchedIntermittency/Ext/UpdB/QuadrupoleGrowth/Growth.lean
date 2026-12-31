module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Sample
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Ends
import AnomalousScaling.Prelim.Compare.FaceGeometry
import QuenchedIntermittency.Ext.UpdB.Covariance.Spec
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Amplitude
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Induction
import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Step
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Cells

/-!
# Growth of the cell average at fixed `L`

Step D6 of *Quenched intermittency* (`sections/13-bshells.tex:252–282`), (e.bsD.growth), for one
sample with the properties of the event `G_tot` collected in `GoodSample`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel IntermittentField
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

/-- The smallness of the errors, from the smallness of `Y = L² 3^{6L} √γ`. -/
private theorem error_bounds {L : ℕ} (hL : 1 ≤ L) {γ C Ce Ct C₆ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct)
    (hY : (729 * C + 4 * Ce + 25 * (Ct * Ce) + 13000 + |C₆|) *
      ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1) :
    C * (√L * (3 : ℝ) ^ (6 * L + 6) * √γ) ≤ 1 ∧ Ce * √(L * γ) ≤ 1 ∧
      Ce * (L * √L * √γ) ≤ 1 / 4 ∧ Ct * (Ce * (L * √L * √γ)) ≤ 1 / 25 ∧
      γ * (3 * L + 10) ≤ 1 / 1000 ∧ C₆ * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1 := by
  have hs := Real.sqrt_nonneg γ
  obtain ⟨b1, b2, b3, -, b5, -⟩ := size_bounds hL (√γ) hs
  set Y := (L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ
  have hY0 : 0 ≤ Y := by positivity
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have w1 : 0 ≤ C * Y := by positivity
  have w2 : 0 ≤ Ce * Y := by positivity
  have w3 : 0 ≤ Ct * Ce * Y := by positivity
  have w4 : 0 ≤ |C₆| * Y := by positivity
  have hY' : 729 * (C * Y) + 4 * (Ce * Y) + 25 * (Ct * Ce * Y) + 13000 * Y + |C₆| * Y ≤ 1 := by
    linarith only [hY]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left b5 hC
    rw [pow_add]
    norm_num only
    linarith only [this, hY', w1, w2, w3, w4, hY0]
  · have h1 : √(L * γ) ≤ Y := by
      rw [Real.sqrt_mul (Nat.cast_nonneg L)]
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.2 (Or.inr hl)) hs).trans b2
    have := mul_le_mul_of_nonneg_left h1 hCe
    linarith only [this, hY', w1, w2, w3, w4, hY0]
  · have := mul_le_mul_of_nonneg_left b3 hCe
    linarith only [this, hY', w1, w2, w3, w4, hY0]
  · have := mul_le_mul_of_nonneg_left b3 (mul_nonneg hCt hCe)
    linarith only [this, hY', w1, w2, w3, w4, hY0]
  · have h1 : γ ≤ √γ := Real.le_sqrt_self_iff.2 hγ1
    have h2 : γ * (3 * L + 10) ≤ √γ * (13 * L) :=
      mul_le_mul h1 (by linarith only [hl]) (by positivity) hs
    linarith only [h2, b2, hY', w1, w2, w3, w4, hY0]
  · have := mul_le_mul_of_nonneg_right (le_abs_self C₆) hY0
    linarith only [this, hY', w1, w2, w3, w4, hY0]

private theorem gainRate_mono {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {b b' : ℝ}
    (h : b ≤ b') : gainRate d cstar b ≤ gainRate d cstar b' := by
  have h3 := quadConst_pos hd
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  rw [gainRate, gainRate]
  gcongr

private theorem gainRate_pos {d : ℕ} (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {b : ℝ}
    (hb : 0 < b) : 0 < gainRate d cstar b := by
  have h3 := quadConst_pos hd
  have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have h5 : (0 : ℝ) < spacing d := spacing_pos d
  have h6 := Real.sqrt_pos.2 hc
  rw [gainRate]
  positivity

/-- **Growth at fixed `L` (Step D6, (e.bsD.growth)).** The constants `β`, `r₀`, `J`, `L_min`, `c_g`,
`c_w` and `N_L` are chosen in this order and depend on `d`, `c_*`, `σ_*` and the constants of the
event `G_tot`; the threshold `γ₁` depends also on `κ` and `C_mol`. The constant `C₆` stands for the
smallness which Step D5 requires. -/
theorem exists_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (σs : ℝ) (hσs : 0 < σs) (Csh Cfl Cerr C₆ : ℝ)
    (hCsh : 0 ≤ Csh) (hCfl : 0 ≤ Cfl) (hCerr : 0 ≤ Cerr) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ ∃ r₀ : ℕ, quadR₀ d ≤ r₀ ∧ ∃ J : ℕ, quadJ₀ d + 4 ≤ J ∧
    ∃ Lmin : ℕ, r₀ + quadM d + J + 2 ≤ Lmin ∧ ∃ cg : ℝ, 0 < cg ∧ ∃ cw : ℝ, 0 < cw ∧ cw ≤ 1 ∧
    ∃ NL : ℕ → ℕ, (∀ L, 4 ≤ NL L) ∧
    ∀ κ : ℝ, 2 / 3 < κ → ∀ Cmol : ℝ, ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      σs ^ 2 ≤ integratedCovariance ρ hρ →
      ∀ L : ℕ, Lmin ≤ L → (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ →
      (C₆ * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1 ∧ γ * (3 * L + 10) ≤ 1 / 1000) ∧
      ∀ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      ∀ f : Vec d → Mat d, IsTiltMean M β Z f →
      ∀ (n : ℤ) (N : ℕ), NL L ≤ N →
      molecularRatio M.nu γ cstar (n + 2) ≤ max 1 Cmol / (blockLength κ γ : ℝ) →
      ∀ ω : ℤ → ShellField d, GoodSample M ω f γ n (n + N) L J Csh Cfl Cerr →
      1 / 4 * Real.exp (cg * L * √γ * (N - NL L)) ≤
        vecNorm (matVecMul (cubeMatrix M.nu_pos (n + N) 0 (cube 0 n) ω) (basisVec 0)) := by
  obtain ⟨C, γa, J₁, hC, hγa, hγa4, hstep⟩ :=
    exists_descent_step d hd cstar hcstar Csh Cfl Cerr hCsh hCfl hCerr
  obtain ⟨Ct, hCt, htop⟩ := exists_top_scale d hd
  choose CJ hCJ hcell using exists_cell_readout d
  obtain ⟨Cd, -, hcov⟩ := integratedCovariance_spec d hd
  have hg := gainRate_pos hd hcstar.1 (pow_pos hσs 2)
  obtain ⟨β, hβ, hβ4, r₀, hr₀, J, hJ₁, hJ, Lmin, hLmin1, -, hLmin, cw, hcw, hcw1, hgrow⟩ :=
    exists_abstract_growth d hd (G := gainRate d cstar Cd) hg hC (2 * Ct * Cerr)
      (729 * C + 4 * Cerr + 25 * (Ct * Cerr) + 13000 + |C₆|) (quadR₀ d) J₁ 1 CJ
  refine ⟨β, hβ, hβ4, r₀, hr₀, J, hJ, Lmin, hLmin, gainRate d cstar (σs ^ 2) * β / 16, by positivity,
    cw, hcw, hcw1,
    fun L ↦ 4 + (phaseLength (max (2 * Ct * Cerr) (8 * C)) (8 * C) β L + 1) * J,
    fun L ↦ Nat.le_add_right 4 _, ?_⟩
  intro κ hκ Cmol
  obtain ⟨γb, hγb, hamp⟩ := exists_amplitude_near d hd cstar κ hcstar hκ (max 1 Cmol)
    (zero_le_one.trans (le_max_left _ _))
  refine ⟨min γa γb, lt_min hγa hγb, (min_le_left _ _).trans hγa4, ?_⟩
  intro γ hγ hγ1 M hM hRot ρ hρ hσ L hL hLγ
  have hγa' := hγ1.trans (min_le_left _ _)
  have hγ4 := hγa'.trans hγa4
  have hL1 : 1 ≤ L := hLmin1.trans hL
  have hγ1' : γ ≤ 1 := hγ4.trans (by norm_num)
  have err (h : (729 * C + 4 * Cerr + 25 * (Ct * Cerr) + 13000 + |C₆|) *
      ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1) :=
    error_bounds hL1 hγ hγ1' (zero_le_one.trans hC) hCerr hCt.le h
  constructor
  · obtain ⟨_, _, _, h⟩ := hgrow L hL _ le_rfl
    obtain ⟨-, -, -, -, e5, e6⟩ := err (h γ hγ hγ1' hLγ).1
    exact ⟨e6, e5⟩
  intro Z hZ f hf n N hN hmol ω hgood
  obtain ⟨Q, s1, s2, h⟩ := hgrow L hL N hN
  obtain ⟨k1, k2, k3, k4, h⟩ := h γ hγ hγ1' hLγ
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := err k1
  obtain ⟨-, -, -, hcov0, hcov1, -⟩ := hcov cstar hcstar γ hγ hγ4 M hM hRot
  have hrec := h _ (gainRate_mono hd hcstar.1 hσ) (gainRate_mono hd hcstar.1 hcov1)
  obtain ⟨u, hu, hcellu⟩ := exists_cell_solution M hgood.lowerTail (m := n + N) (n := n) (by omega)
  rw [hcellu]
  obtain ⟨t1, t2, t3⟩ := htop M ω (n + N) u hu _ hgood.full e3 e4
  have hampr (r : ℤ) (hr : n ≤ r) (i : ℤ) (hi : i ∈ ({r - 3 * (L : ℤ) - 3, r, r + 2} : Set ℤ)) :
      |(3 : ℝ) ^ (γ * (r : ℝ)) / sigmaBar M i - (√cstar)⁻¹ * √γ| ≤
        1 / 100 * ((√cstar)⁻¹ * √γ) := by
    refine hamp γ M hγ (hγ1.trans (min_le_right _ _)) hM hRot n L e5 hmol i r ?_ ?_ <;>
      rcases hi with rfl | rfl | rfl <;> first | omega | (rw [abs_le]; omega)
  let ξ : ℕ → Vec d := fun q ↦ originSlope (n + N - 2 - q * J) u.toFun
  let E : ℕ → ℝ := fun q ↦
    affineExcessScaled (n + N - q * J) (cube 0 (n + N - q * J)) u.toFun
  have hbase := hrec ξ E (fun q ↦ affineExcessScaled_nonneg' _ _ _)
    (by simpa only [ξ, Nat.cast_zero, zero_mul, sub_zero] using t1)
    (by simpa only [ξ, Nat.cast_zero, zero_mul, sub_zero] using t2)
    (by
      simp only [ξ, E, Nat.cast_zero, zero_mul, sub_zero]
      exact t3.trans_eq (by ring))
    (by
      intro q hq hpos hcone hle
      have hqN : 4 + (q + 1) * J ≤ N :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right J (by omega : q + 1 ≤ Q)) 4).trans s1
      have hqN' : 4 + ((q : ℤ) + 1) * J ≤ N := by exact_mod_cast hqN
      have hJ0 : (0 : ℤ) ≤ J := Int.natCast_nonneg J
      have hqJ : (0 : ℤ) ≤ q * J := by positivity
      have hexp : ((q : ℤ) + 1) * J = q * J + J := by ring
      have hr : n ≤ n + N - 2 - q * J := by omega
      have r1 : n + (N : ℤ) - 2 - q * J + 2 = n + N - q * J := by ring
      have r2 : n + (N : ℤ) - 2 - (q + 1 : ℕ) * J + 2 = n + N - (q + 1 : ℕ) * J := by ring
      have r3 : n + (N : ℤ) - 2 - q * J - J = n + N - 2 - (q + 1 : ℕ) * J := by push_cast; ring
      have h := hstep γ hγ hγa' M hM hRot β hβ hβ4 r₀ J L hr₀ hJ hJ₁ (hLmin.trans hL) Z hZ f hf n
        (n + N) ω hgood e1 e2 e3 u hu.weak (n + N - 2 - q * J) hr (by omega) (hampr _ hr)
      simp only [r1, r3, r2] at h
      exact h hpos hcone hle)
  obtain ⟨z1, z2, z3⟩ := hbase
  -- the cell
  have s1' : 4 + (Q : ℤ) * J ≤ N := by exact_mod_cast s1
  have s2' : (N : ℤ) < 4 + (Q : ℤ) * J + J := by exact_mod_cast s2
  have hqJ : (0 : ℤ) ≤ (Q : ℤ) * J := by positivity
  set l : ℤ := n + N - 2 - (Q : ℤ) * J with hl
  have hl2 : n + (N : ℤ) - (Q : ℤ) * J = l + 2 := by rw [hl]; ring
  have hzE : E Q = affineExcessScaled (l + 2) (cube 0 (l + 2)) u.toFun := by
    simp only [E, hl2]
  have hnl : n ≤ l := by omega
  have hη : 0 < (√cstar)⁻¹ * √γ :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 hcstar.1)) (Real.sqrt_pos.2 hγ)
  have hratio : sigmaBar M (l + 2) ≤ 2 * sigmaBar M l :=
    (ratio_bounds (Annealed.sigmaBar M l).2 (Annealed.sigmaBar M l).2 (Annealed.sigmaBar M _).2 hη
      (hampr l hnl l (Or.inr (Or.inl rfl))) (hampr l hnl l (Or.inr (Or.inl rfl)))
      (hampr l hnl (l + 2) (Or.inr (Or.inr rfl)))).2
  have hpos : 0 < ξ Q 0 := lt_of_lt_of_le (by positivity) z1
  rw [hzE] at z3
  have hfin := hcell J M ω (n + N) l n (by omega) (by omega) (by omega) u hu.weak hratio
    ((hgood.centered l hnl (by omega)).trans e3)
    ((hgood.centered (l + 2) (by omega) (by omega)).trans e3)
    _ k2 k3 hpos z2 z3 k4
  have hfin' : ξ Q 0 / 2 ≤ vecNorm (volumeAverageVec (cube 0 n) u.grad) := hfin
  refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right z1 zero_le_two) hfin')
  have hp := fun y : ℝ ↦ (Real.exp_pos y).le
  linarith only [hp (gainRate d cstar (σs ^ 2) * β / 16 * L * √γ * ((N : ℝ) -
    (4 + (phaseLength (max (2 * Ct * Cerr) (8 * C)) (8 * C) β L + 1) * J : ℕ)))]

end QuenchedIntermittency.QuadrupoleGrowth
