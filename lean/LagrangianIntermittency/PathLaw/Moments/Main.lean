module

public import LagrangianIntermittency.Frozen.lagMaxStructureFn_fixed_upper
public import LagrangianIntermittency.Frozen.Defs.lagExpect
import LagrangianIntermittency.PathLaw.Moments.Compare
import LagrangianIntermittency.PathLaw.Moments.Scale
import LagrangianIntermittency.PathLaw.Moments.Time
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Heights.Profile
import AnomalousScaling.Model.Core.Facts

/-! # Lemma 14.1(a): moments of the rescaled path observables

`sections/11-law.tex:29-47` and `13-tree.tex:79-83`. Along a sequence of shell models with `γ_N → 0`,
`m_N − n_N → ∞`, `ϱ_{n_N+2} ≤ R` and `H_{m_N}(n_N) → λ`:
* `lllaw1_normalized_le`: `3^{-nq} S^{L,*}_q(m,n;ξ)` and `3^{-nq} D^L_q(m,n;ξ)` are bounded, eventually
  and uniformly in the unit vector `ξ` (the consequence used at `13-tree.tex:83`);
* `lllaw1_moments_uniform`, `lllaw1_moments` (e.law.moments; the first with the constant chosen before the
  sequence): `𝔼[sup_{s ≤ t₀} |𝖬̃_s|^p + Ã_{t₀}^{p/2}]` is bounded, eventually and
  uniformly in `ξ`, with `3^{-np} (𝖬*_{t₀τ_n})^p = (sup_{s ≤ t₀} |𝖬̃_s|)^p` and
  `3^{-np} A_{t₀τ_n}^{p/2} = Ã_{t₀}^{p/2}`.
The bound is "eventually `≤ C`", which is stronger than the `limsup` of the paper. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

/-- The eventual bound `3^{-nq} S^{L,*}_q(m,n;ξ) ≤ C` and `3^{-nq} D^L_q(m,n;ξ) ≤ C`, uniformly in
the unit vector `ξ` (`13-tree.tex:83`, Corollary 3.3(a) with `B_R(H) ≤ (1 + R) H`). -/
theorem lllaw1_normalized_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * q)) * lagMaxStructureFn (M N) hd (hγ N) q (m N) (n N) ξ
          ≤ ENNReal.ofReal C ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * q)) *
          lagDissipationFn (M N) hd (hγ N) q (m N) (n N) ξ ≤ ENNReal.ofReal C := by
  obtain ⟨γ₁, C, hγ₁, -, hC0, H⟩ := lllaw1_scale_bound d hd cstar hcstar R (lam + 1) q (by linarith) hq
  refine ⟨C, ?_⟩
  have h1 : ∀ᶠ N in atTop, γ N ≤ γ₁ := hγ0.eventually (ge_mem_nhds hγ₁)
  have h2 : ∀ᶠ N in atTop, 2 ≤ m N - n N := hmn.eventually_ge_atTop 2
  have h3 : ∀ᶠ N in atTop, height (M N).nu (γ N) cstar (m N) (n N) ≤ lam + 1 :=
    hlim.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2, h3] with N hN1 hN2 hN3 ξ hξ
  exact H (γ N) (hγ N) hN1 (M N) (hM N) (hRot N) ξ hξ (n N) (m N) (by omega) (hϱ N) hN3

/-- **Lemma 14.1(a)** of *Lagrangian intermittency* (`l.law.moments`, (e.law.moments),
`sections/11-law.tex:29-35`) with the printed dependence of the constant: for every real `p ≥ 2` there is one
`C`, chosen from the data `d, c*` and from `R`, `λ`, `t₀`, `p` before the sequence of models, such that along
every sequence with `γ_N → 0`, `m_N - n_N → ∞`, `ϱ_{n_N+2} ≤ R` and `H_{m_N}(n_N) → λ`, eventually and for
every unit vector `ξ`, `𝔼[(sup_{s ≤ t₀} |𝖬̃_s|)^p + Ã_{t₀}^{p/2}] ≤ C`. This is stronger than the printed
bound for the `limsup`. -/
theorem lllaw1_moments_uniform (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R lam : ℝ) (hlam : 0 ≤ lam) (t₀ : ℝ) (p : ℝ) (hp : 2 ≤ p) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, ∀ (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32), Tendsto γ atTop (𝓝 0) →
      ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) (γ N) cstar) →
      (∀ N, IsRotationInvariant (M N)) → ∀ m n : ℕ → ℤ,
      Tendsto (fun N ↦ m N - n N) atTop atTop →
      (∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam) →
      ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
        lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
          ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) *
            (pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω)
                (t₀ * diffusiveTime (M N) (n N)).toNNReal w ^ p +
              pathDissipation (cube 0 (m N)) (M N).nu
                (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
                  (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
                    (cube_isDomain 0 (m N)).2.1) ξ 0)
                (t₀ * diffusiveTime (M N) (n N)).toNNReal w ^ (p / 2))) ≤ ENNReal.ofReal C := by
  obtain ⟨k, -, γ₂, hγ₂, HT⟩ := lllaw1_exists_time_shift d hd cstar hcstar t₀
  obtain ⟨γ₁, C, hγ₁, -, hC0, H⟩ := lllaw1_scale_bound d hd cstar hcstar R (lam + 1) p (by linarith) hp
  have hc := hcstar.1
  refine ⟨(3 : ℝ) ^ ((k : ℝ) * p) * (C + C), ?_⟩
  intro γ hγ hγ0 M hM hRot m n hmn hϱ hlim
  have h1 : ∀ᶠ N in atTop, γ N ≤ min γ₁ γ₂ := hγ0.eventually (ge_mem_nhds (lt_min hγ₁ hγ₂))
  have h2 : ∀ᶠ N in atTop, (k : ℤ) + 2 ≤ m N - n N := hmn.eventually_ge_atTop _
  have h3 : ∀ᶠ N in atTop, height (M N).nu (γ N) cstar (m N) (n N) ≤ lam + 1 :=
    hlim.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2, h3] with N hN1 hN2 hN3 ξ hξ
  have hγ1 : γ N ≤ γ₁ := hN1.trans (min_le_left _ _)
  have hγ2 : γ N ≤ γ₂ := hN1.trans (min_le_right _ _)
  have hτ : t₀ * diffusiveTime (M N) (n N) ≤ diffusiveTime (M N) (n N + k) :=
    HT (γ N) (hγ N).1 hγ2 (M N) (hM N) (hRot N) (n N)
  have hk0 : (0 : ℤ) ≤ k := by omega
  obtain ⟨hs1, -⟩ := height_sub_mem (ν := (M N).nu) (cstar := cstar) (hγ N).1 hc (m := m N)
    (l := n N) (l' := n N + k) (by omega) (by omega)
  have hHk : height (M N).nu (γ N) cstar (m N) (n N + k) ≤ lam + 1 := by linarith
  have hR' : molecularRatio (M N).nu (γ N) cstar (n N + k + 2) ≤ R :=
    (Corollaries.LLN.molecularRatio_anti (ν := (M N).nu) (hγ N).1 hc (l := n N + 2)
      (l' := n N + k + 2) (by omega)).trans (hϱ N)
  obtain ⟨hB1, hB2⟩ := H (γ N) (hγ N) hγ1 (M N) (hM N) (hRot N) ξ hξ (n N + k) (m N) (by omega)
    hR' hHk
  have hle := lllaw1_lagExpect_le (M N) (hM N) hc hd (hγ N) (by linarith : 0 ≤ p) (m N) (n N + k) ξ
    (c := ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p))) ENNReal.ofReal_ne_top
    (t := (t₀ * diffusiveTime (M N) (n N)).toNNReal) (Real.toNNReal_le_toNNReal hτ)
  have hsplit : ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) =
      ENNReal.ofReal ((3 : ℝ) ^ ((k : ℝ) * p)) *
        ENNReal.ofReal ((3 : ℝ) ^ (-((n N + k : ℤ) : ℝ) * p)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    ring
  refine hle.trans ?_
  rw [hsplit, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hC0 hC0]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  exact add_le_add hB1 hB2

/-- Lemma 14.1(a) (e.law.moments), `limsup sup_ξ 𝔼[(sup_{s ≤ t₀} |𝖬̃_s|)^p + Ã_{t₀}^{p/2}] ≤ C`
for every real `p ≥ 2`, in the form "eventually, for every unit `ξ`, at most `C`":
`3^{-np}` times `(𝖬*_{t₀τ_n})^p + A_{t₀τ_n}^{p/2}`, with `A` computed with AZ's representative
`solutionGrad` of `∇u_m[ξ]`. -/
theorem lllaw1_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (t₀ : ℝ) (p : ℝ) (hp : 2 ≤ p) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p)) *
          (pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω)
              (t₀ * diffusiveTime (M N) (n N)).toNNReal w ^ p +
            pathDissipation (cube 0 (m N)) (M N).nu
              (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
                (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
                  (cube_isDomain 0 (m N)).2.1) ξ 0)
              (t₀ * diffusiveTime (M N) (n N)).toNNReal w ^ (p / 2))) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := lllaw1_moments_uniform d hd cstar hcstar R lam hlam t₀ p hp
  exact ⟨C, hC γ hγ hγ0 M hM hRot m n hmn hϱ hlim⟩

end LagrangianIntermittency.PathLaw
