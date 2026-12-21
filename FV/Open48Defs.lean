import FV.TransferTools
import FV.TransferDefs
import FV.CompletionBoxMeander

/-!
# FV results 46 and 48, open parts: shared definitions and the meander premise

* `fvp_Phi δ γ`: the backwards meander path `γ ∈ C([−1,1],ℝ²)` (law `M̂` of `IsMeanderLaw`, the
  meander lives on `[−1,0]` read backwards) turned into a forward path on `[0,1]`, rescaled to
  duration `1 − δ` and stopped there: `s ↦ √(1−δ) γ(−(s ∧ (1−δ))/(1−δ))`. Under the backwards
  block path normalization of Prop. `ed-full-ac`, this is the `M_{1−δ}` of the paper.
* `fvp_box σ C = [σ/C, Cσ]²`. With `σ = fve_B_sig δ = √(δ/(1−δ))`, the condition
  `γ(−1) ∈ fvp_box σ C` says that `fvp_Phi δ γ (1−δ) ∈ [C⁻¹√δ, C√δ]²` (the paper's `B_δ(C)`).
* `fvp_meLaw`: the explicit finite-dimensional law of the duration-one cone meander at times
  `0 < τ₀ < ⋯ < τ_j = 1`, in whitened polar coordinates.
* `Imported.MeanderFdd`: the classical identification of the finite-dimensional distributions
  of the meander `M̂` (Shimura 1985, Garbit 2009).
* `fvp_MeanderDom`: eq. `ed-meander-comparison` (with eq. `ed-density`) in the form used by
  the proof of Prop. `ed-full-ac`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

noncomputable section

namespace FV

open GMS.XA (PathT)

/-- The time `−s` of `[−1,1]` (clamped). -/
def fvp_negT (s : ℝ) : Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num) (-s)

/-- **The rescaled forward meander path** `s ↦ √(1−δ) γ(−(s ∧ (1−δ))/(1−δ))`. -/
def fvp_Phi (δ : ℝ) (γ : PathT) : fvx_E 1 :=
  ⟨fun s => √(1 - δ) • γ (fvp_negT (min (s : ℝ) (1 - δ) / (1 - δ))), by
    unfold fvp_negT; fun_prop⟩

/-- The box `[σ/C, Cσ]²`. -/
def fvp_box (σ C : ℝ) : Set (ℝ × ℝ) := Icc (σ / C) (C * σ) ×ˢ Icc (σ / C) (C * σ)

/-- The meander density in polar coordinates at times `τ₀ < ⋯ < τ_j = 1` (area weights
included), up to the normalizing constant `c`:
`c τ₀^{−1−λ} h(z₀) e^{−r₀²/(2τ₀)} ∏ q_{τ_{i+1}−τ_i}(z_i, z_{i+1}) ∏ r_i`. -/
def fvp_mej (ω c : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  c * τ 0 ^ (-1 - fva_lam ω) * fva_hpol ω (z 0).1 (z 0).2 * Real.exp (-(z 0).1 ^ 2 / (2 * τ 0)) *
    fva2b_mid ω τ z * ∏ i, (z i).1

/-- The meander `j+1`-time law (Cartesian coordinates of the whitened plane). -/
def fvp_meLaw (ω c : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) : Measure (Fin (j + 1) → ℝ × ℝ) :=
  ((fvx_pi ω j).withDensity fun z => ENNReal.ofReal (fvp_mej ω c τ z)).map
    fun z i => polarCoord.symm (z i)

namespace Imported

/-- **Finite-dimensional distributions of the quadrant Brownian meander** (imported).

Let `M̂` be the meander law of the backwards meander theorem (any `M̂` with
`GMS.PS.IsMeanderLaw p M̂`: the weak limit of the laws of `Zᵐ|_{[−1,0]}` given that
`X(1−m,0)` has no burgers; by GMSI Thm 5.1 / `GMS.Imported.MeanderLimit` it is the law of
`t ↦ Ẑ(−t)` with `Ẑ` the correlated Brownian motion of eq. `eqn-bm-cov` started at `0` and
conditioned to stay in the quadrant up to time `1`; it is unique). After the whitening map
`A = fvx_whiteH p` (which sends the covariance `Σ` to the identity and the quadrant to the wedge
`W` of angle `ω = fvx_omega p`), the forward path `u ↦ A γ(−u)` is the standard planar Brownian
meander of duration one in `W` started at the vertex. Its finite-dimensional law at times
`0 < τ₀ < ⋯ < τ_j = 1` has, in polar coordinates `(r, θ)` and with respect to
`∏ dr_i dθ_i`, the density
`c τ₀^{−1−λ} h(z₀) e^{−r₀²/(2τ₀)} ∏_{i<j} q_{τ_{i+1}−τ_i}(z_i, z_{i+1}) ∏ r_i`
(`λ = π/ω`, `h(r,θ) = r^λ sin(λθ)`, `q` the killed heat kernel of `W`, `fva_qpol`), for a
constant `c > 0`. This is the limit as `x → 0` of the law of Brownian motion from `x` given
survival up to time `1`, using `q_t(x,z) ∼ c' h(x) t^{−1−λ} h(z) e^{−|z|²/(2t)}` and
`P_x(T_W > 1) ∼ c'' h(x)` (Bessel asymptotics).

References: M. Shimura, *Excursions in a cone for two-dimensional Brownian motion*,
J. Math. Kyoto Univ. 25 (1985) 433–443, Thm 2 and eq. (3.2); R. Garbit, *Brownian motion
conditioned to stay in a cone*, J. Math. Kyoto Univ. 49 (2009) 573–592, Thm 1.1 and §2;
D. Denisov, V. Wachtel, *Random walks in cones*, Ann. Probab. 43 (2015), eq. (2.4).
CAUTION: as for `MeanderEndpointDensity`, stated for any `IsMeanderLaw` limit, so this includes
the identification of that limit with the cone meander (GMSI Thm 5.1). -/
def MeanderFdd : Prop :=
  ∀ (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (Mhat : Measure PathT),
    GMS.PS.IsMeanderLaw p Mhat → ∃ c : ℝ, 0 < c ∧
      ∀ (j : ℕ) (τ : Fin (j + 1) → ℝ), StrictMono τ → 0 < τ 0 → τ (Fin.last j) = 1 →
        Mhat.map (fun γ i => fvx_whiteH p hp0 hp1 (γ (fvp_negT (τ i)))) =
          fvp_meLaw (fvx_omega p) c τ

end Imported

/-- **Eq. `ed-meander-comparison`** (with eq. `ed-density`), in the form used in Prop.
`ed-full-ac`: for `C > 1` there is `C₁` such that for every `δ ∈ (0, 1/2)` the rescaled meander
of duration `1 − δ`, restricted to its endpoint box, is at most `C₁ δ^{1+μ}` times the excursion
`E` stopped at `1 − δ`. -/
def fvp_MeanderDom (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ Mhat : Measure PathT, GMS.PS.IsMeanderLaw p Mhat →
    ∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E → ∀ C : ℝ, 1 < C → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        (Mhat.restrict {γ | γ fve_B_e ∈ fvp_box (fve_B_sig δ) C}).map (fvp_Phi δ) ≤
          ENNReal.ofReal (C₁ * δ ^ (1 + GMS.coneMu p)) • E.map (fvt_stop (1 - δ))

end FV
