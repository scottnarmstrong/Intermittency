module

public import AnomalousScaling.Exports.LagrangianP2
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.exitThreshold
public import LagrangianIntermittency.Invariance.Parameters.Defs
import IntermittentField.Exponents.Dimension.Cells

/-!
# The event `𝒢(y)` of Proposition 4.6, Step 1

`sections/10-clt.tex:66-68`. The event on which the estimates of §13 are proved is the finite
intersection of
* `±ω ∈ Ω_♮` and `±ω ∈ Q(U_j, γ^{1/3})` for `U_j = y + □_{n+K+j}`, `j ∈ {0,1}` (`llclt1_qSet`);
* `Ξ ≤ 3` together with the exit bound of Proposition 4.5(b), in the form of `exit_estimate`, at the
  finitely many cases `(n+k₀, n+K+j, y)` and `(n_l, n_l, z)`, `z ∈ 𝒵_l`, `l ∈ {1,2}`
  (`llclt1_exitSet`).

The second item is the source's `Ω₁ ∩ {Ξ ≤ 3}`. Here `K, n₁, n₂, k₀` are those of
`Invariance/Parameters`, and `𝒵_l = 3^{n_l-1}ℤ^d ∩ (U + □_{n_l})` (`llclt1_centers`) with `U = U₁`
for `l = 1` and `U = U₀` for `l = 2`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Pointwise

namespace LagrangianIntermittency.Invariance

variable {d : ℕ}

/-- The centres `3^{h-1}ℤ^d ∩ (y + □_M + □_h)` of the cubes `z + □_h` which cover `y + □_M`
(`10:66`: `𝒵₁` is `llclt1_centers y (n+K+1) n₁`, `𝒵₂` is `llclt1_centers y (n+K) n₂`). -/
@[expose] def llclt1_centers (y : Vec d) (M h : ℤ) : Set (Vec d) :=
  {z | (∃ a : Fin d → ℤ, z = fun i ↦ (a i : ℝ) * 3 ^ (h - 1)) ∧ z ∈ cube y M + cube (0 : Vec d) h}

/-- The samples with `ω ∈ Q(y + □_l, ε)` (ABK26 (5.17)) in ABK's carrier `LowerTailGood`. -/
@[expose] def llclt1_qSet (M : ABKModel d) (Creg CA : ℝ) (l : ℤ) (y : Vec d) (ε : ℝ) :
    Set (ℤ → ShellField d) :=
  {ω | ∃ h : Cutoff.LowerTailGood ω, (⟨ω, h⟩ : Cutoff.CutoffSample d) ∈ qEvent M Creg CA l y ε}

/-- The samples with `Ξ_i(z) ≤ 3` which satisfy the exit bound `e.exit` of Proposition 4.5(b) at the
base scale `n` and the cube `z + □_i`, for both signs, in the form of `exit_estimate` (cutoff `m`;
`Creg, CA, ε₀` are the constants through which `Ξ_i(z)` is defined). -/
@[expose] def llclt1_exitSet (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (Cex cex Creg CA ε₀ : ℝ) (m n i : ℤ) (z : Vec d) : Set (ℤ → ShellField d) :=
  {ω | exitThreshold M Creg CA ε₀ i z ω ≤ 3 ∧
    ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
    ∀ t : ℝ, 0 < t → t ≤ diffusiveTime M n →
      Cex * exitThreshold M Creg CA ε₀ i z ω * t ≤ (3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n →
    ∀ x ∈ closure (cube z (i - 1)),
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
          {p | ContinuousPath.exitTime (cube z i) p ≤ ENNReal.ofReal t} ≤
        ENNReal.ofReal (Real.exp (-(cex * ((3 : ℝ) ^ (2 * (i - n)) * diffusiveTime M n / t))))}

/-- **The event `𝒢(y)`** (`10:68`). `Cex, cex, CregX, CAX, ε₀` are the constants of Proposition 4.5
(`exit_estimate`), `Creg, CA` those of ABK's event `Q` used in the resolvent comparison, `splus` is
`s₊`. -/
@[expose] def llclt1_event (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (Cex cex CregX CAX ε₀ Creg CA splus : ℝ) (m n : ℤ) (y : Vec d) : Set (ℤ → ShellField d) :=
  {ω | (∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
        ω' ∈ OmegaReg d γ ∧ ∀ j : ℕ, j ≤ 1 →
          ω' ∈ llclt1_qSet M Creg CA (n + ltpar_K γ (m - n) + j) y (γ ^ (1 / 3 : ℝ))) ∧
    (∀ j : ℕ, j ≤ 1 → ω ∈ llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n + ltpar_k0 splus)
      (n + ltpar_K γ (m - n) + j) y) ∧
    (∀ z ∈ llclt1_centers y (n + ltpar_K γ (m - n) + 1) (n - ltpar_dn1 γ),
      ω ∈ llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n - ltpar_dn1 γ) (n - ltpar_dn1 γ) z) ∧
    ∀ z ∈ llclt1_centers y (n + ltpar_K γ (m - n)) (n - ltpar_dn2 γ (ltpar_K γ (m - n))),
      ω ∈ llclt1_exitSet hd hγ M Cex cex CregX CAX ε₀ m (n - ltpar_dn2 γ (ltpar_K γ (m - n)))
        (n - ltpar_dn2 γ (ltpar_K γ (m - n))) z}

/-- The centres of a smaller cube are centres of a larger one (the case `j = 0` of `𝒵₁`). -/
theorem llclt1_centers_mono (y : Vec d) {M M' : ℤ} (hM : M ≤ M') (h : ℤ) :
    llclt1_centers y M h ⊆ llclt1_centers y M' h := by
  rintro z ⟨ha, hz⟩
  refine ⟨ha, Set.add_subset_add_right ?_ hz⟩
  rw [IntermittentField.Dimension.cube_eq_ball, IntermittentField.Dimension.cube_eq_ball]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hM) zero_le_two)

/-- There are finitely many centres. -/
theorem llclt1_centers_finite (y : Vec d) (M h : ℤ) : (llclt1_centers y M h).Finite := by
  have hs : (0 : ℝ) < 3 ^ (h - 1) := zpow_pos (by norm_num) _
  set R : ℝ := ((3 : ℝ) ^ M + 3 ^ h) / 2 with hR
  refine ((Set.Finite.pi fun i : Fin d ↦ Set.finite_Icc ⌊(y i - R) / 3 ^ (h - 1)⌋
    ⌈(y i + R) / 3 ^ (h - 1)⌉).image fun (a : Fin d → ℤ) (i : Fin d) ↦
      (a i : ℝ) * 3 ^ (h - 1)).subset ?_
  rintro z ⟨⟨a, rfl⟩, hz⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.1 hz
  refine ⟨a, fun i _ ↦ ?_, rfl⟩
  have h1 := (dist_le_pi_dist u y i).trans
    (IntermittentField.Dimension.closure_cube_eq y M ▸ subset_closure hu)
  have h2 := (dist_le_pi_dist v 0 i).trans
    (IntermittentField.Dimension.closure_cube_eq (0 : Vec d) h ▸ subset_closure hv)
  rw [Real.dist_eq, abs_le] at h1 h2
  have h3 : u i + v i = (a i : ℝ) * 3 ^ (h - 1) := congrFun huv i
  rw [Pi.zero_apply] at h2
  constructor
  · refine Int.cast_le.1 ((Int.floor_le _).trans ((div_le_iff₀ hs).2 ?_))
    rw [hR]
    linarith only [h1.1, h2.1, h3]
  · refine Int.cast_le.1 (le_trans ((le_div_iff₀ hs).2 ?_) (Int.le_ceil _))
    rw [hR]
    linarith only [h1.2, h2.2, h3]

end LagrangianIntermittency.Invariance
