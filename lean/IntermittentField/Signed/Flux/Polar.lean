module

public import IntermittentField.Signed.Flux.Ae
public import IntermittentField.Signed.Flux.Quadratic
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.sobolevPairing
import IntermittentField.Inviscid.MeasureProps.Pos.Identity
import IntermittentField.Frozen.sobolevPairing_eq
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
import IntermittentField.Inviscid.Limit.Dict

/-!
# The polarized energy identity

`sections/01-statements.tex:192-204`, `sections/07-inviscid.tex:256-260, 274-275`. Almost surely, for every energy
measure `μ`, every cutoff `χ ∈ C_c^∞(D)` and all `a, b`: the pairings `⟨L⁰, g a (u_b∇χ)⟩` exist, and
`σ₀ (∫ χ dμ)_{ab} = −½(j_a(u_b∇χ) + j_b(u_a∇χ))`, where `j_a ψ = sobolevPairing (3γ/4) L⁰ (g a ψ)`.
This is the first line of (e.A.DR): `sgflux_ae` identifies `j_a` with the flux `ivbalFlux`, `ivpos_identity` gives the
quadratic form, and `sgflux_polar_aux` polarizes it.
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The `Vec d` form of `u_c ∇χ` is the field of `ivbalI`. -/
theorem sgfluxVec_cutoff [NeZero d] (ω : ℤ → ShellField d) (c : Fin d) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) :
    sgfluxVec (fun x ↦ inviscidSolution 0 (Pi.single c 1) ω (WithLp.ofLp x) •
        fun l ↦ fderiv ℝ χ x (EuclideanSpace.single l 1)) =
      fun y i ↦ inviscidSolution 0 (Pi.single c 1) ω y *
        fderiv ℝ (fun y : Vec d ↦ χ (WithLp.toLp 2 y)) y (basisVec i) := by
  funext y i
  simp [sgfluxVec, sgflux_fderiv_toLp χ (h1.differentiable (by simp)) y i]

/-- **Polarization of the interior identity** (e.A.DR, first line; 07:256-260, 274-275): for `γ ≤ γ_A`, almost surely, for
every energy measure `μ`, cutoff `χ ∈ C_c^∞(D)` and `a, b`: the pairings `⟨L⁰, g a (u_b∇χ)⟩`, `⟨L⁰, g b (u_a∇χ)⟩` exist
and `σ₀ (∫ χ dμ)_{ab} = −½(j_a(u_b∇χ) + j_b(u_a∇χ))`, `j_a ψ = sobolevPairing (3γ/4) L⁰ (g a ψ)`. -/
theorem sgflux_polar (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ σ₀ : {v : ℝ // 0 < v}, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure,
        let L := fun Φ ↦ signedGradientPairing ω (testMatrix Φ)
        let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun a x ↦
          inviscidSolution 0 (Pi.single a 1) ω (WithLp.ofLp x)
        let j : Fin d → (EuclideanSpace ℝ (Fin d) → Vec d) → ℝ := fun a ψ ↦
          sobolevPairing (3 / 4 * γ) L (sgfluxG ω a ψ)
        ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          tsupport χ ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        let gradχ : EuclideanSpace ℝ (Fin d) → Vec d := fun x l ↦
          fderiv ℝ χ x (EuclideanSpace.single l 1)
        ∀ a b : Fin d,
          (IsSobolevPairing (3 / 4 * γ) L (sgfluxG ω a fun x ↦ u b x • gradχ x) (j a fun x ↦ u b x • gradχ x) ∧
            IsSobolevPairing (3 / 4 * γ) L (sgfluxG ω b fun x ↦ u a x • gradχ x) (j b fun x ↦ u a x • gradχ x)) ∧
          σ₀.1 * (∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω) a b =
            -(1 / 2) * (j a (fun x ↦ u b x • gradχ x) + j b (fun x ↦ u a x • gradχ x)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, h₁', hAe⟩ := sgflux_ae d hd cstar hcstar
  obtain ⟨γ₂, h₂, hid⟩ := ivpos_identity d hd cstar hcstar
  obtain ⟨γ₃, h₃, hU⟩ := existsUnique_isInviscidLimit d hd cstar hcstar
  obtain ⟨γ₄, h₄, hsel⟩ := inviscid_selection d hd cstar hcstar
  obtain ⟨γ₅, h₅, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) γ₅, lt_min (lt_min (lt_min h₁ h₂) (lt_min h₃ h₄)) h₅,
    fun γ hγ hle M hM hrot σ₀ hσ μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5⟩ := hle
  obtain ⟨α, κ₀, κ', C, -, -, -, hM'⟩ := hsel γ hγ l4
  choose s hs using fun m ↦ (hsig γ hγ l5 M hM hrot m).exists
  have : (comap Subtype.val (𝓝[>] (0 : ℝ)) : Filter {v : ℝ // 0 < v}).NeBot := ivlim_neBot
  have hσ0 : σ₀.1 = s 0 := tendsto_nhds_unique hσ (hs 0).2
  have hlin := (hM' M hM hrot s fun m ↦ (hs m).2).2.2.2
  filter_upwards [hAe γ hγ l1 M hM hrot σ₀ hσ, hU γ hγ l3 M hM hrot,  hlin,
    hid γ hγ l2 M hM hrot μ hμ s (fun m ↦ (hs m).2) σ₀ hσ0] with ω hP hU hlin hid
  obtain rfl : M.gamma = γ := hM.1
  intro L u j χ h1 h2 h3 gradχ a b
  have hγ' : 0 < M.gamma ∧ M.gamma ≤ 1 / 32 := ⟨hγ, l1.trans h₁'⟩
  have hχ := sgflux_ivposTest h1 h2 h3
  have hadm c := sgflux_admissible_cutoff M hγ' σ₀ hP.1 (ξ := Pi.single c 1) (hU 0 _) h1 h2 h3
  have hpair c ψ (hψ : ivbalAdmissible M.gamma (sgfluxVec ψ)) :
      sobolevPairing (3 / 4 * M.gamma) L (sgfluxG ω c ψ) = ivbalFlux M.gamma σ₀ ω (Pi.single c 1) (sgfluxVec ψ) :=
    sobolevPairing_eq (hP.2 c ψ hψ)
  have hψ c := sgfluxVec_cutoff ω c h1
  have key := sgflux_polar_aux M hγ' σ₀ hP.1 (hU 0) (hlin 0) hχ (A := ∫ᵛ x, χ (WithLp.toLp 2 x) ∂• μ ω)
    (hid.2 _ hχ) a b (sgflux_integral_symm (hid.1) (hμ.1 ω) hχ.1.continuous a b)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [j, u, gradχ]
    rw [hpair a _ (hadm b)]
    exact hP.2 a _ (hadm b)
  · simp only [j, u, gradχ]
    rw [hpair b _ (hadm a)]
    exact hP.2 b _ (hadm a)
  · simp only [j, u, gradχ]
    rw [hpair a _ (hadm b), hpair b _ (hadm a), hψ a, hψ b]
    exact key

end IntermittentField
