module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Angular
public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Stacked
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Sites
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Cells
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Readout
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.ShellSum
import SpontaneousStochasticity.Newton.Kernel

/-! # The quadrupole response of stacked shells

Step D3 of `sections/13-bshells.tex`, (e.bsD.quad) (lines 206–220), for a bounded matrix field `f`
which vanishes off the cells of the sites in `□_L ∖ □_{r₀}` and whose integral over the cell of `z`
is `m 𝐀(z/|z|)` up to `δ`. The affine slope of the response on `□_{-J}` is
`κ_d log 3 D₀^{-d} m (J - J₀ - 2) L_eff 𝐃_q ξ` up to an error with one factor `L` or `J²`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellGrowth QuenchedIntermittency.ShellTilt
open IntermittentField IntermittentField.Dimension SpontaneousStochasticity.Newton
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- `J₀ = 4 + ⌈log₃ (4 √d)⌉`. -/
@[expose] noncomputable def quadJ₀ (d : ℕ) : ℕ := 4 + ⌈Real.logb 3 (4 * √d)⌉₊

/-- `M_d = 2 + ⌈log₃ √d⌉`. -/
@[expose] noncomputable def quadM (d : ℕ) : ℕ := 2 + ⌈Real.logb 3 √d⌉₊

/-- The lower bound `4 + ⌈log₃ (4 D₀ √d)⌉` for `r₀`. -/
@[expose] noncomputable def quadR₀ (d : ℕ) : ℕ := 4 + ⌈Real.logb 3 (4 * spacing d * √d)⌉₊

/-- `L_eff = L - r₀ - M_d - J + J₀ + 1`. -/
@[expose] noncomputable def effLength (d r₀ J L : ℕ) : ℝ := (L : ℝ) - r₀ - quadM d - J + quadJ₀ d + 1

private theorem le_three_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (h : ⌈Real.logb 3 x⌉₊ ≤ n) :
    x ≤ (3 : ℝ) ^ n := by
  have h1 : Real.logb 3 x ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast] at h1
  exact h1

/-- The strain `𝐃_q` does not increase the length of a vector. -/
theorem vecNorm_quadStrain_le [NeZero d] (hd : 2 ≤ d) (ξ : Vec d) :
    vecNorm (matVecMul (quadStrain d) ξ) ≤ vecNorm ξ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_of_sq_le_sq ?_ (vecNorm_nonneg _)
  rw [vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
  unfold vecNormSq vecDot
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : matVecMul (quadStrain d) ξ i = _ := Matrix.mulVec_diagonal _ _ _
  have h2 : (if i = 0 then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) ^ 2 ≤ 1 := by
    split_ifs
    · norm_num
    · have h3 : 1 / ((d : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith only [hd'])]; linarith only [hd']
      have h4 : 0 ≤ 1 / ((d : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [hd'])
      nlinarith only [h3, h4]
  rw [h1]
  have := mul_le_mul_of_nonneg_right h2 (mul_self_nonneg (ξ i))
  linarith only [this]

/-- Replacing `J (L - r₀)` by `(J - J₀ - 2) L_eff`. -/
private theorem abs_length_sub_le {r₀ J L : ℕ} (hJ : quadJ₀ d + 4 ≤ J)
    (hL : r₀ + quadM d + J + 2 ≤ L) :
    |(J : ℝ) * ((L : ℝ) - r₀) - ((J : ℝ) - quadJ₀ d - 2) * effLength d r₀ J L| ≤
      (quadJ₀ d + quadM d + 3) * (L + J ^ 2) := by
  have hJ' : (quadJ₀ d : ℝ) + 4 ≤ J := by exact_mod_cast hJ
  have hL' : (r₀ : ℝ) + quadM d + J + 2 ≤ L := by exact_mod_cast hL
  have hj : (0 : ℝ) ≤ quadJ₀ d := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ quadM d := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  unfold effLength
  set a : ℝ := (quadJ₀ d : ℝ)
  set M : ℝ := (quadM d : ℝ)
  set j : ℝ := (J : ℝ)
  set l : ℝ := (L : ℝ)
  set ρ : ℝ := (r₀ : ℝ)
  have e : j * (l - ρ) - (j - a - 2) * (l - ρ - M - j + a + 1) =
      (a + 2) * (l - ρ) + (j - a - 2) * (M + j - a - 1) := by ring
  have h1 : 0 ≤ (a + 2) * (l - ρ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (j - a - 2) * (M + j - a - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : (a + 2) * (l - ρ) ≤ (a + 2) * l :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (j - a - 2) * (M + j - a - 1) ≤ j * (M + j) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h5 : M * j ≤ M * j ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hm
  have h6 : 0 ≤ M * l := mul_nonneg hm (by linarith)
  have h7 : 0 ≤ a * j ^ 2 := by positivity
  rw [e, abs_of_nonneg (add_nonneg h1 h2)]
  nlinarith only [h3, h4, h5, h6, h7, hL', hr, hm, hJ', hj, sq_nonneg j]

/-- The entries of the pairing of `F̃` with the truncated kernels. -/
private theorem exists_entry_pairing [NeZero d] (i : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → Mat d) (B γ m δ : ℝ) (r₀ L J : ℕ) (r : ℤ) (I : Finset ℤ)
      (Z : Finset (Fin d → ℤ)),
      (∀ a b, Continuous fun x ↦ f x a b) → (∀ x a b, |f x a b| ≤ B) → |m| ≤ B → 0 ≤ δ → 0 ≤ γ →
      quadR₀ d ≤ r₀ → 1 ≤ J → r₀ + quadM d + J ≤ L →
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      (∀ w, (∀ z ∈ Z, w ∉ siteCell z) → f w = 0) →
      (∀ z ∈ Z, ∀ a b, |(∫ w in siteCell z, f w a b) -
        m * angularMatrix ((vecNorm (site z))⁻¹ • site z) a b| ≤ δ) →
      I ⊆ Finset.Ioc (r - 3 * L - 3) r →
      Finset.Icc (r - L) (r - (r₀ + quadM d + J)) ⊆ I → ∀ b c : Fin d,
      |(∫ x, stackedField f γ r I x b c * (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)) -
          J * (m / (spacing d : ℝ) ^ d * (newtonSphereArea d * (((L : ℝ) - r₀) * Real.log 3)) *
            ∫ ξ : USphere d, dipoleAngle i b (WithLp.ofLp ξ.1) *
              angularMatrix (WithLp.ofLp ξ.1) b c ∂sphereProb d)| ≤
        C * (B * (L + J ^ 2 + γ * J * L * (L + J)) + δ * J * L) := by
  have hd : 0 < d := NeZero.pos d
  have hα (b c : Fin d) : ContDiff ℝ ∞ fun y : Vec d ↦ angularMatrix y b c := by
    unfold angularMatrix
    fun_prop
  have h (b c : Fin d) := exists_cell_pairing hd (contDiff_dipoleAngle i b) (hα b c)
  choose C hC hcell using h
  obtain ⟨C₂, hC₂, hst⟩ := exists_stacked_pairing hd (quadM d)
  set K := ∑ b, ∑ c, C b c with hK
  have hKC (b c : Fin d) : C b c ≤ K :=
    (Finset.single_le_sum (f := fun c ↦ C b c) (fun c _ ↦ (hC b c).le) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun b ↦ ∑ c, C b c)
        (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ (hC b c).le) (Finset.mem_univ b))
  have hK0 : 0 < K := (hC ⟨0, hd⟩ ⟨0, hd⟩).trans_le (hKC _ _)
  refine ⟨C₂ + K, by positivity, ?_⟩
  intro f B γ m δ r₀ L J r I Z hf hB hm hδ hγ hr₀ hJ hL hZ hoff hmean hI hI' b c
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hm
  have hd1 : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hD : (0 : ℝ) < spacing d := spacing_pos d
  have hs1 : 4 * spacing d * √d ≤ (3 : ℝ) ^ r₀ :=
    le_three_pow (by positivity) (by unfold quadR₀ at hr₀; omega)
  have hs2 : 4 * √d * (3 : ℝ) ^ r₀ ≤ (3 : ℝ) ^ L := by
    have h1 : √d ≤ (3 : ℝ) ^ ⌈Real.logb 3 √d⌉₊ := le_three_pow hd1 le_rfl
    have h2 : 4 * √d ≤ (3 : ℝ) ^ quadM d := by
      rw [quadM, pow_add]
      nlinarith only [h1, hd1]
    calc _ ≤ (3 : ℝ) ^ quadM d * (3 : ℝ) ^ r₀ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (3 : ℝ) ^ (quadM d + r₀) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : ∀ x, f x ≠ 0 → x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀ := fun x hx ↦ by
    by_contra hxs
    exact hx (hoff x fun z hz hxz ↦ hxs ((hZ z).1 hz hxz))
  have h1 := hst f B γ r₀ L J r I hf hB hs hγ hJ hL hI hI' i b c
  have h2 := hcell b c r₀ L hs1 hs2 Z hZ (fun w ↦ f w b c) B m δ (hf b c) (fun w ↦ hB w b c) hm hδ
    (fun w hw ↦ by rw [hoff w hw, Matrix.zero_apply]) (fun z hz ↦ hmean z hz b c)
  rw [← dipoleKernel_eq] at h2
  set P := ∫ w, f w b c * dipoleKernel i b w
  set X := ∫ x, stackedField f γ r I x b c * (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)
  set Q := m / (spacing d : ℝ) ^ d * (newtonSphereArea d * (((L : ℝ) - r₀) * Real.log 3)) *
    ∫ ξ : USphere d, dipoleAngle i b (WithLp.ofLp ξ.1) *
      angularMatrix (WithLp.ofLp ξ.1) b c ∂sphereProb d
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hJL : (J : ℝ) ≤ L := by exact_mod_cast (show J ≤ L by omega)
  have h3 : |J * P - J * Q| ≤ K * (B * J + δ * J * L) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hJ0]
    have h4 : |P - Q| ≤ K * (B + δ * L) :=
      h2.trans (mul_le_mul_of_nonneg_right (hKC b c) (by positivity))
    exact (mul_le_mul_of_nonneg_left h4 hJ0).trans_eq (by ring)
  have hE : (J : ℝ) ≤ L + J ^ 2 + γ * J * L * (L + J) := by
    have : 0 ≤ γ * J * L * (L + J) := by positivity
    linarith only [this, hJL, sq_nonneg (J : ℝ)]
  have h5 := mul_le_mul_of_nonneg_left hE hB0
  have h6 : 0 ≤ δ * J * L := by positivity
  calc |X - J * Q| ≤ |X - J * P| + |J * P - J * Q| := abs_sub_le _ _ _
    _ ≤ C₂ * B * (L + J ^ 2 + γ * J * L * (L + J)) + K * (B * J + δ * J * L) := add_le_add h1 h3
    _ ≤ C₂ * B * (L + J ^ 2 + γ * J * L * (L + J)) +
        K * (B * (L + J ^ 2 + γ * J * L * (L + J)) + δ * J * L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [h5]) hK0.le)
    _ ≤ _ := by linarith only [mul_nonneg hC₂.le h6]

/-- **(e.bsD.quad)** for a bounded matrix field with prescribed cell integrals. -/
theorem exists_quadrupole_slope (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → Mat d) (B γ m δ : ℝ) (r₀ L J : ℕ) (r : ℤ) (I : Finset ℤ)
      (Z : Finset (Fin d → ℤ)),
      (∀ a b, Continuous fun x ↦ f x a b) → (∀ x a b, |f x a b| ≤ B) → |m| ≤ B → 0 ≤ δ → 0 ≤ γ →
      quadR₀ d ≤ r₀ → quadJ₀ d + 4 ≤ J → r₀ + quadM d + J + 2 ≤ L →
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      (∀ w, (∀ z ∈ Z, w ∉ siteCell z) → f w = 0) →
      (∀ z ∈ Z, ∀ a b, |(∫ w in siteCell z, f w a b) -
        m * angularMatrix ((vecNorm (site z))⁻¹ • site z) a b| ≤ δ) →
      I ⊆ Finset.Ioc (r - 3 * L - 3) r →
      Finset.Icc (r - L) (r - r₀ - quadM d - J + quadJ₀ d) ⊆ I →
      ∀ (ξ : Vec d) (ψ : H10Function (cube (0 : Vec d) 0)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) ψ.toH1Function
        (fun y ↦ matVecMul (stackedField f γ r I y) ξ) →
      ∀ hψ : MemLp ψ.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) (-(J : ℤ)))),
        vecNorm (affineSlope (cube (0 : Vec d) (-(J : ℤ)))
            (isBox_cube (0 : Vec d) (-(J : ℤ))).affineDomain (hψ.toLp _) -
          (quadConst d * Real.log 3 / (spacing d : ℝ) ^ d * m * ((J : ℝ) - quadJ₀ d - 2) *
            effLength d r₀ J L) • matVecMul (quadStrain d) ξ) ≤
          C * (B * (L + J ^ 2 + γ * J * L * (L + J)) + δ * J * L) * vecNorm ξ := by
  obtain ⟨C₁, hC₁, hread⟩ := exists_slope_readout d
  choose C hC hpair using fun i : Fin d ↦ exists_entry_pairing i
  set K := ∑ i, C i with hK
  have hKC (i : Fin d) : C i ≤ K :=
    Finset.single_le_sum (f := C) (fun i _ ↦ (hC i).le) (Finset.mem_univ i)
  have hK0 : 0 < K := (hC 0).trans_le (hKC 0)
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set Ω := newtonSphereArea d with hΩdef
  have hΩ : 0 < Ω := newton_sphereArea_pos hd0
  have hD : (0 : ℝ) < spacing d := spacing_pos d
  set q := quadConst d * Real.log 3 / (spacing d : ℝ) ^ d with hq
  have hq0 : 0 < q := div_pos (mul_pos (quadConst_pos hd) (Real.log_pos (by norm_num)))
    (by positivity)
  set C₄ : ℝ := quadJ₀ d + quadM d + 3 with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  refine ⟨d * (Ω⁻¹ * (d ^ 2 * (C₁ + K)) + q * C₄), by positivity, ?_⟩
  intro f B γ m δ r₀ L J r I Z hf hB hm hδ hγ hr₀ hJ hL hZ hoff hmean hI hI' ξ ψ hψ hψL
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hm
  have hs : ∀ x, f x ≠ 0 → x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀ := fun x hx ↦ by
    by_contra hxs
    exact hx (hoff x fun z hz hxz ↦ hxs ((hZ z).1 hz hxz))
  have hIr : ∀ k ∈ I, k ≤ r := fun k hk ↦ (Finset.mem_Ioc.1 (hI hk)).2
  have hξ := vecNorm_nonneg ξ
  set E := B * (L + J ^ 2 + γ * J * L * (L + J)) + δ * J * L with hE
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hE1 : B * (L + J ^ 2) ≤ E := by
    have h1 : 0 ≤ B * (γ * J * L * (L + J)) := by positivity
    have h2 : 0 ≤ δ * J * L := by positivity
    linarith only [h1, h2, hE]
  have hE2 : B * L ≤ E := by
    have h1 : 0 ≤ B * (J : ℝ) ^ 2 := by positivity
    linarith only [h1, hE1]
  have hE0 : 0 ≤ E := (mul_nonneg hB0 hL0).trans hE2
  rw [mul_assoc (d : ℝ), mul_assoc (d : ℝ)]
  refine vecNorm_le_of_abs_le fun i ↦ ?_
  have h1 := hread _ ((d : ℝ) ^ 2 * (B * L * vecNorm ξ)) (by positivity)
    (memVectorL2_stackedForcing hf γ r I ξ) (vecNorm_stackedForcing_le hB hγ hs hIr ξ) ψ hψ J hψL i
  set s := affineSlope (cube (0 : Vec d) (-(J : ℤ)))
    (isBox_cube (0 : Vec d) (-(J : ℤ))).affineDomain (hψL.toLp _) with hsdef
  set Q := m / (spacing d : ℝ) ^ d * (Ω * (((L : ℝ) - r₀) * Real.log 3)) with hQ
  let A (b c : Fin d) : ℝ := ∫ ξ : USphere d, dipoleAngle i b (WithLp.ofLp ξ.1) *
    angularMatrix (WithLp.ofLp ξ.1) b c ∂sphereProb d
  let X (b c : Fin d) : ℝ :=
    ∫ x, stackedField f γ r I x b c * (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)
  have hX (b c : Fin d) : |X b c - J * (Q * A b c)| ≤ K * E :=
    (hpair i f B γ m δ r₀ L J r I Z hf hB hm hδ hγ hr₀ (by omega) (by omega) hZ hoff hmean hI
      (fun k hk ↦ hI' (by
        have := Finset.mem_Icc.1 hk
        exact Finset.mem_Icc.2 ⟨this.1, by omega⟩)) b c).trans
      (mul_le_mul_of_nonneg_right (hKC i) hE0)
  -- the pairing as a double sum
  have hker (b : Fin d) : Continuous (fun x ↦ scaledKernel i b (J + 1) x - scaledKernel i b 1 x) ∧
      HasCompactSupport (fun x ↦ scaledKernel i b (J + 1) x - scaledKernel i b 1 x) := by
    rw [← coordDeriv_readoutTest]
    exact ⟨(contDiff_coordDeriv (contDiff_readoutTest i _) b).continuous,
      hasCompactSupport_coordDeriv (readoutTest_support i (by omega)).1 b⟩
  have hint (b c : Fin d) : Integrable fun x ↦ ξ c * (stackedField f γ r I x b c *
      (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)) :=
    (((continuous_stackedField hf γ r I b c).mul (hker b).1).integrable_of_hasCompactSupport
      (hker b).2.mul_left).const_mul _
  have hsum : (∫ x, ∑ b, matVecMul (stackedField f γ r I x) ξ b *
      (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)) = ∑ b, ∑ c, ξ c * X b c := by
    have he (x : Vec d) : ∑ b, matVecMul (stackedField f γ r I x) ξ b *
        (scaledKernel i b (J + 1) x - scaledKernel i b 1 x) = ∑ b, ∑ c, ξ c *
          (stackedField f γ r I x b c * (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (∑ c, stackedField f γ r I x b c * ξ c) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    simp only [he]
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ hint b c]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ hint b c]
    exact Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _
  rw [hsum] at h1
  have hmain : ∑ b, ∑ c, ξ c * (J * (Q * A b c)) =
      -(J * Q * (quadConst d * matVecMul (quadStrain d) ξ i)) := by
    rw [Finset.sum_comm]
    have he (c : Fin d) : ∑ b, ξ c * (J * (Q * A b c)) =
        -(J * Q * (quadConst d * (quadStrain d i c * ξ c))) := by
      have h := integral_dipoleAngle_angularMatrix hd i c
      calc _ = ξ c * J * Q * ∑ b, A b c := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
        _ = _ := by
            rw [show ∑ b, A b c = _ from h]
            ring
    simp only [he, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  have hdiff : |(∑ b, ∑ c, ξ c * X b c) - ∑ b, ∑ c, ξ c * (J * (Q * A b c))| ≤
      (d : ℝ) ^ 2 * (K * E * vecNorm ξ) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    have hin (b : Fin d) : |∑ c, ξ c * (X b c - J * (Q * A b c))| ≤ d * (K * E * vecNorm ξ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
        (K * E * vecNorm ξ) fun c _ ↦ ?_).trans_eq ?_)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul (hX b c) (abs_apply_le_vecNorm ξ c) (abs_nonneg _) (by positivity)
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (d * (K * E * vecNorm ξ)) fun b _ ↦ hin b).trans_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hmain, sub_neg_eq_add] at hdiff
  set v := matVecMul (quadStrain d) ξ i with hv
  have hvb : |v| ≤ vecNorm ξ :=
    (abs_apply_le_vecNorm _ i).trans (vecNorm_quadStrain_le hd ξ)
  -- the slope against `J (L - r₀)`
  have h2 : |s i - q * m * (J * ((L : ℝ) - r₀)) * v| ≤
      Ω⁻¹ * (d ^ 2 * (C₁ + K)) * E * vecNorm ξ := by
    have h3 : Ω * (s i - q * m * (J * ((L : ℝ) - r₀)) * v) =
        (Ω * s i + ∑ b, ∑ c, ξ c * X b c) -
          ((∑ b, ∑ c, ξ c * X b c) + J * Q * (quadConst d * v)) := by
      rw [hq, hQ]
      ring
    have h4 : Ω * |s i - q * m * (J * ((L : ℝ) - r₀)) * v| ≤
        d ^ 2 * (C₁ + K) * E * vecNorm ξ := by
      have h8 (t : ℝ) : Ω * |t| = |Ω * t| := by rw [abs_mul, abs_of_pos hΩ]
      rw [h8, h3]
      refine (abs_sub _ _).trans ((add_le_add h1 hdiff).trans ?_)
      have h5 : C₁ * ((d : ℝ) ^ 2 * (B * L * vecNorm ξ)) ≤ C₁ * ((d : ℝ) ^ 2 * (E * vecNorm ξ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hE2 hξ) (by positivity)) hC₁.le
      linarith only [h5]
    exact ((le_inv_mul_iff₀ hΩ).2 h4).trans_eq (by ring)
  have h6 : |q * m * (J * ((L : ℝ) - r₀)) * v -
      q * m * ((J : ℝ) - quadJ₀ d - 2) * effLength d r₀ J L * v| ≤ q * C₄ * E * vecNorm ξ := by
    rw [show q * m * (J * ((L : ℝ) - r₀)) * v -
      q * m * ((J : ℝ) - quadJ₀ d - 2) * effLength d r₀ J L * v = q * (m * ((J : ℝ) *
        ((L : ℝ) - r₀) - ((J : ℝ) - quadJ₀ d - 2) * effLength d r₀ J L)) * v by ring, abs_mul,
      abs_mul, abs_of_pos hq0, abs_mul]
    have h7 := mul_le_mul hm (abs_length_sub_le hJ hL) (abs_nonneg _) hB0
    have h8 : B * (C₄ * (L + J ^ 2)) ≤ C₄ * E := by
      linarith only [mul_le_mul_of_nonneg_left hE1 hC₄0.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (h7.trans h8) hq0.le) hvb (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_sub_le _ (q * m * (J * ((L : ℝ) - r₀)) * v) _).trans
    ((add_le_add h2 h6).trans_eq ?_)
  ring

end QuenchedIntermittency.ShellQuadrupole
