module

public import AnomalousScaling.Prelim.Defs.Error
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Fields
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.MeanResponse
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# What Step D6 uses of the event `G_tot`

The bounds for one fixed sample which Step D6 of *Quenched intermittency*
(`sections/13-bshells.tex:252–282`) takes from the event `G_tot` of Steps D4 and D5: the shells
`A_sh(k)`, the fluctuations `A_fl(r)`, and the coarse-graining errors of (e.bsD.errors).
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ}

/-- The fluctuation `∑_{k=s+1}^r (𝐣_k - 𝐅_k)`. -/
@[expose] noncomputable def fluctuation (ω : ℤ → ShellField d) (f : Vec d → Mat d) (γ : ℝ) (s r : ℤ)
    (x : Vec d) : Mat d :=
  ∑ k ∈ Finset.Ioc s r, (ω k x - (3 : ℝ) ^ (γ * k) • f (((3 : ℝ) ^ k)⁻¹ • x))

variable [NeZero d]

/-- The properties of a sample of `G_tot` used in Step D6, with `r_* = r - 3L - 3`. The constants
`Csh`, `Cfl`, `Cerr` are those of `A_sh(k)`, `A_fl(r)` and (e.bsD.errors). -/
structure GoodSample (M : ABKModel d) (ω : ℤ → ShellField d) (f : Vec d → Mat d) (γ : ℝ) (n m : ℤ)
    (L J : ℕ) (Csh Cfl Cerr : ℝ) : Prop where
  /-- The coefficient fields are defined by their infrared cutoffs. -/
  lowerTail : Cutoff.LowerTailGood ω
  /-- `A_sh(k)`: the shell and its first two derivatives. -/
  shell : ∀ k, n - 3 * L - 3 < k → k ≤ m →
    shellSize γ k (cube (0 : Vec d) (k + 3 * L + 10)) (ω k) ≤ ENNReal.ofReal (Csh * √L)
  /-- `A_fl(r)`: the response to the fluctuation, on the three cubes used in the readout. -/
  fluct : ∀ r, n ≤ r → r ≤ m → ∀ (a : Fin d) (ψ : H10Function (cube (0 : Vec d) r)),
    IsPoisson (sigmaBar M (r - 3 * L - 3)) ψ
      (fun x ↦ matVecMul (fluctuation ω f γ (r - 3 * L - 3) r x) (basisVec a)) →
    ∀ l ∈ ({r - (J : ℤ), r - J + 2, r} : Set ℤ),
      cubeOscillation (cube 0 l) l ψ.toH1Function.toFun ≤ Cfl * √(J * L * γ)
  /-- `E_fine(r) ≤ C √(Lγ)`. -/
  fine : ∀ r, n ≤ r → r ≤ m →
    homogErrorS (1 / 64) 1 0 r (coeffField M.nu (r - 3 * L - 3) ω) (sigmaBar M (r - 3 * L - 3)) ≤
      Cerr * √(L * γ)
  /-- `e(r) ≤ C L^{3/2} √γ`. -/
  centered : ∀ r, n ≤ r → r ≤ m →
    homogErrorS (1 / 64) 1 0 r (Separation.qibTilde M.nu ω m r) (sigmaBar M r) ≤
      Cerr * (L * √L * √γ)
  /-- `E_full(m) ≤ C L^{3/2} √γ`. -/
  full : homogErrorS (1 / 64) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤ Cerr * (L * √L * √γ)

/-- The bound `A_sh(k)` on a cube `□_r` with `r_* < k`. -/
theorem GoodSample.shell_le {M : ABKModel d} {ω : ℤ → ShellField d} {f : Vec d → Mat d} {γ : ℝ}
    {n m : ℤ} {L J : ℕ} {Csh Cfl Cerr : ℝ} (h : GoodSample M ω f γ n m L J Csh Cfl Cerr) {r : ℤ}
    (hr : n ≤ r) (k : ℤ) (hk : r - 3 * L - 3 < k) (hkm : k ≤ m) :
    shellSize γ k (cube (0 : Vec d) r) (ω k) ≤ ENNReal.ofReal (Csh * √L) := by
  refine le_trans ?_ (h.shell k (by omega) hkm)
  exact mul_le_mul_right (biSup_mono fun x hx ↦ compare_cube_mono (0 : Vec d) (by omega) hx) _

end QuenchedIntermittency.QuadrupoleGrowth
