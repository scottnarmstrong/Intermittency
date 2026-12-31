module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import SpontaneousStochasticity.Brown.Path
public import LagrangianIntermittency.Frozen.Defs.windowOf
import LagrangianIntermittency.Invariance.Bind.Sample
import LagrangianIntermittency.Invariance.Event.Prob
import LagrangianIntermittency.Invariance.Parameters.Eta

/-! # Proposition 4.6, the invariance principle at the scale of the cells

`sections/01-statements.tex:542-562`, proof `sections/10-clt.tex:38-115`. The event `𝒢(y)` is
`Invariance.llclt1_event`; the two estimates on it are `Invariance.llinv_exists_sample`, and the error
function is `η(γ, k) = max {η₀(s₋), η₁}` at `K = K(γ, k)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Provider

/-- Proposition 4.6 (`01-statements.tex:542–562`), invariance principle at the scale of the cells.
`γ₂ ≤ γ_SS`, `N₂` and `c` depend only on `d`, `c*`, `s₊`; `η : (0,γ₂] × ℕ → [0,∞)` depends only on `d`, `c*`,
`s₋`, `s₊` and tends to `0` as `γ → 0` and `k → ∞`. For a law with `γ ≤ γ₂`, every `ν`, `m ≥ n + N₂` and
`y ∈ ℝ^d`, with `K = min{⌈|log₃γ|/24⌉, ⌊(m−n)/2⌋ − 4}`, `U = y + □_{n+K}`, `η = η(γ, m−n)`, there is an event
`𝒢(y)` with `ℙ[𝒢(y)ᶜ] ≤ exp(−c γ^{−1/3} |log γ|^{−6})` on which, for both signs and every
`x ∈ y + □̄_{n+K−1}`: (a) `e.clt.fixed` for every `s ∈ [s₋,s₊]` and every `ψ : ℝ^d → [−1,1]` with Lipschitz
constant at most one, and `𝖯^x_{±ω}[T(U) ≤ 2s₊τ_n] ≤ η`; (b) `e.clt.path` for every
`Ψ : C([0,s₊];ℝ^d) → [−1,1]` with Lipschitz constant at most one for the uniform norm. (The event is written
through its complement, `ℙ[𝒢ᶜ] ≤ …` with the outer measure, which is equivalent to the existence of a
measurable such event.) -/
theorem invariance_cell_scale (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (splus : ℝ) (hsplus : 0 < splus) :
    ∃ γ₂ : ℝ, ∃ N₂ : ℕ, ∃ c : ℝ, 0 < γ₂ ∧ γ₂ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ sminus : ℝ, 0 < sminus → sminus ≤ splus →
    ∃ η : ℝ → ℕ → ℝ, (∀ g k, 0 ≤ η g k) ∧
      Tendsto (fun q : ℝ × ℕ ↦ η q.1 q.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₂ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + N₂ ≤ m → ∀ y : Vec d,
      let K : ℤ := min ⌈|Real.logb 3 γ| / 24⌉ (⌊((m - n : ℤ) : ℝ) / 2⌋ - 4)
      let U : Set (Vec d) := cube y (n + K)
      let τ : ℝ := diffusiveTime M n
      let e : ℝ := η γ (m - n).toNat
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤
          ENNReal.ofReal (Real.exp (-(c * γ ^ (-(1 / 3 : ℝ)) / |Real.log γ| ^ 6))) ∧
        ∀ ω ∈ G, ∀ ω' ∈ ({ω, ShellField.negateSequence ω} : Set (ℤ → ShellField d)),
        ∀ x ∈ closure (cube y (n + K - 1)),
          let L : Measure (ContinuousPath (Vec d)) :=
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω' x).toMeasure
          (∀ s ∈ Set.Icc sminus splus, ∀ ψ : Vec d → ℝ, (∀ v, |ψ v| ≤ 1) →
              (∀ v v', |ψ v - ψ v'| ≤ Book.Ch02.vecNorm (v - v')) →
            |∫ w, Set.indicator
                  {w : ContinuousPath (Vec d) | (((s * τ).toNNReal : ℝ≥0) : ℝ≥0∞) <
                    ContinuousPath.exitTime U w}
                  (fun w ↦ ψ ((3 : ℝ) ^ (-n) • (w (s * τ).toNNReal - x))) w ∂L -
              ∫ v, ψ (Real.sqrt (2 * s) • v) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)| ≤ e) ∧
          L {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal (2 * splus * τ)} ≤ ENNReal.ofReal e ∧
          ∀ Ψ : C(Set.Icc (0 : ℝ) splus, Vec d) → ℝ, (∀ φ, |Ψ φ| ≤ 1) →
            (∀ φ φ', |Ψ φ - Ψ φ'| ≤ ⨆ s, Book.Ch02.vecNorm (φ s - φ' s)) →
            |∫ w, Ψ (windowOf 0 splus τ fun t ↦ (3 : ℝ) ^ (-n) • (w t - x)) ∂L -
              ∫ w, Ψ (windowOf 0 splus 1 fun t ↦ w t)
                ∂(Brown.brownianPathLaw (d := d) ⟨1, one_pos⟩ 0).toMeasure| ≤ e :=
  by
  obtain ⟨Cex, cex, hCex, hcex, hcex1, hev⟩ := Invariance.llclt1_exists_event d hd
  obtain ⟨CregX, CAX, ε₀, Creg0, hCreg0, hev'⟩ := hev cstar hcstar
  obtain ⟨γa, Ka, CA, C₂, C₃, hγa, hγa32, hCA, hC₂, hsample⟩ :=
    Invariance.llinv_exists_sample d hd hcstar.1 hCreg0 hCex hcex hcex1 hsplus
  obtain ⟨γc, c, Kc, hγc, -, hc, -, hprob⟩ := hev' splus hsplus Creg0 le_rfl CA hCA
  refine ⟨min γa γc, 2 * max Ka Kc + 8, c, lt_min hγa hγc, (min_le_left _ _).trans hγa32, hc,
    fun sminus hsm _ ↦ ?_⟩
  set η : ℝ → ℕ → ℝ := fun g k ↦ max (max
    (Invariance.ltpar_eta0 C₂ cex splus g (Invariance.ltpar_K g k) sminus)
    (Invariance.ltpar_eta1 C₃ cex splus g (Invariance.ltpar_K g k))) 0 with hη
  refine ⟨η, fun g k ↦ le_max_right _ _, ?_, fun γ hγ hγ₂ M hM hrot n m hnm y ↦ ?_⟩
  · have h := ((Invariance.ltpar_tendsto_eta0 (C := C₂) (sp := splus) (s := sminus) hcex).max
      (Invariance.ltpar_tendsto_eta1 (C := C₃) hcex hsplus)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_self, max_self] at h
  intro K U τ e
  have hK : Invariance.ltpar_K γ (m - n) = K := by
    have h : ⌊((m - n : ℤ) : ℝ) / 2⌋ = (m - n) / 2 := by
      exact_mod_cast Rat.floor_intCast_div_natCast (m - n) 2
    simp only [K, Invariance.ltpar_K, h]
  have he : e = max (max (Invariance.ltpar_eta0 C₂ cex splus γ K sminus)
      (Invariance.ltpar_eta1 C₃ cex splus γ K)) 0 := by
    have h : (((m - n).toNat : ℕ) : ℤ) = m - n := Int.toNat_of_nonneg (by omega)
    simp only [e, hη, h, hK]
  refine ⟨Invariance.llclt1_event hd hγ M Cex cex CregX CAX ε₀ Creg0 CA splus m n y,
    hprob γ hγ (hγ₂.trans (min_le_right _ _)) M hM hrot n m (by omega) y,
    fun ω hω ω' hω' x hx ↦ ?_⟩
  intro L
  have h := hsample γ hγ (hγ₂.trans (min_le_left _ _)) M hM n m (by omega) y CregX CAX ε₀ CA le_rfl
    ω hω ω' hω' x (by rwa [hK])
  rw [hK] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : 0 ≤ γ ^ (1 / 8 : ℝ) / sminus := div_nonneg (Real.rpow_nonneg hγ.1.le _) hsm.le
  have h4 : 0 ≤ (1 + √splus) * γ ^ (1 / 240 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hγ.1.le _)
  have hθ : 0 ≤ Invariance.ltpar_theta cex (Invariance.ltpar_k0 splus) K := (Real.exp_pos _).le
  have hη0 : Invariance.ltpar_eta0 C₂ cex splus γ K sminus ≤ e :=
    he ▸ (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨fun s hs ψ hψ1 hψ ↦ ?_, h2.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hη0)),
    fun Ψ hΨ1 hΨ ↦ (h3 Ψ hΨ1 hΨ).trans (he ▸ (le_max_right _ _).trans (le_max_left _ _))⟩
  · refine (h1 s ⟨hsm.trans_le hs.1, hs.2⟩ ψ hψ1 hψ).trans (le_trans ?_ hη0)
    unfold Invariance.ltpar_eta0
    have := hγ.1
    gcongr
    exact hs.1
  · unfold Invariance.ltpar_eta0
    exact le_trans (by linarith) (le_mul_of_one_le_left (add_nonneg (add_nonneg h0 h4) hθ) hC₂)

end LagrangianIntermittency.Provider
