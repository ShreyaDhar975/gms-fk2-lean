import FV.EndpointCount
import FV.BrownianCone
import FV.TransferDefs
import FV.BulkDefs
import FV.OuterArcDefs
import GMSConeTimes.ConeLimit4
import GMSConeTimes.ConeLimit2

/-!
# FV §16–17 (results 53–56, 58): definitions, premises and statements

Source: `source/finite_volume_proof_reviewed.tex` l.5462–6070; `source/FV_PLAN.md` §1, results
53–58, chunk G.

## Continuum cone data of a path `z : ℝ → ℝ²` on `[0, T]` (paper l.160–175, l.5470–5500)

* `fvg_Cone z s t`: `z(r) ≥ z(t)` coordinatewise for `r ∈ [s,t]`;
* `fvg_IsCT z t`: `t > 0` is a weak backward quadrant-cone time (`∃ s ∈ [0,t)` with cone);
* `fvg_v z t = inf {s ∈ [0,t] : cone on [s,t]}` (entrance time);
* `fvg_u z t = sup ({s ∈ [0,t) : inf_{[s,t]} u < u(t), inf_{[s,t]} v < v(t)} ∪ {0})`;
* `fvg_Dir z t b`: coordinate `b` (`H` = first, `C` = second) agrees at `v(t)` and `t`;
* `fvg_tau z T a r`: the first cone time `t ≥ a` of duration `t - v(t) ≥ r`, value `T` if none.
  It is defined through the cone detector (eq. `cl-cone-detector`):
  `inf ({t ∈ [max a r, T] : cone on [t-r, t]} ∪ {T})`; the identification with the paper's
  definition is `fvg_tau_spec` (FV/ConesTau.lean).
* `fvg_MaxCT z b c a t`: `[v(t), t]` is a maximal cone interval in `I = (b,c)` containing `a`
  (not strictly contained in the interior of another cone interval in `I`).

## Discrete data

* `fvg_Zn n X = GMS.PS.Zfull n X` (`Zⁿ(t) = n^{-1/2} D(nt)`, equal to the paths of
  `fvf_Zn2`/`fvt_W` on `[0,2]`);
* `fvg_Tn n X = {(i-1)/n : X_i = F, 1 ≤ i ≤ 2n}`; `fvg_DDir n X t b`: discrete direction (type `b`
  of the burger at `φ(i)`, `t = (i-1)/n`);
* `tauDisc n a r X` (FV/EndpointCount.lean): the uncapped discrete first time `τ_n^{a,r}`;
* `fvg_iMax n X b c a`: right endpoint `i_n` of the maximal flexible-order interval in `nI`
  containing `na` (GMS `IsMaxFT`), `⌊na⌋` if there is none.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-! ## Continuum cone data -/

/-- Cone inequality on `[s,t]`: `z(t) ≤ z(r)` coordinatewise for all `r ∈ [s,t]`. -/
def fvg_Cone (z : ℝ → ℝ × ℝ) (s t : ℝ) : Prop := ∀ r ∈ Icc s t, z t ≤ z r

/-- Weak backward quadrant-cone time (paper l.162). -/
def fvg_IsCT (z : ℝ → ℝ × ℝ) (t : ℝ) : Prop := 0 < t ∧ ∃ s, 0 ≤ s ∧ s < t ∧ fvg_Cone z s t

/-- Entrance time `v_z(t)` (infimum of the admissible `s ∈ [0,t]`). -/
def fvg_v (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ := sInf {s | 0 ≤ s ∧ s ≤ t ∧ fvg_Cone z s t}

/-- `u_z(t)` (paper l.166–169), with `sup ∅ = 0` through the extra point `0`. -/
def fvg_u (z : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  sSup ({s | 0 ≤ s ∧ s < t ∧ (∃ r ∈ Icc s t, (z r).1 < (z t).1) ∧
    ∃ r ∈ Icc s t, (z r).2 < (z t).2} ∪ {0})

/-- `a_k^z(t) = sup ({s ∈ [0,t) : z_k(s) < z_k(t)} ∪ {0})` (paper l.5800). -/
def fvg_a (z : ℝ → ℝ × ℝ) (b : Burger) (t : ℝ) : ℝ :=
  sSup ({s | 0 ≤ s ∧ s < t ∧ crd b (z s) < crd b (z t)} ∪ {0})

/-- Direction `b` of the cone time `t`: coordinate `b` agrees at `v(t)` and `t`. -/
def fvg_Dir (z : ℝ → ℝ × ℝ) (t : ℝ) (b : Burger) : Prop :=
  crd b (z (fvg_v z t)) = crd b (z t)

/-- First cone time after `a` of duration `≥ r`, value `T` if none (paper l.5486). -/
def fvg_tau (z : ℝ → ℝ × ℝ) (T a r : ℝ) : ℝ :=
  sInf ({t | max a r ≤ t ∧ t ≤ T ∧ fvg_Cone z (t - r) t} ∪ {T})

/-- `[v(t), t]` is a maximal cone interval in `(b,c)` containing `a`. -/
def fvg_MaxCT (z : ℝ → ℝ × ℝ) (b c a t : ℝ) : Prop :=
  fvg_IsCT z t ∧ b < fvg_v z t ∧ t < c ∧ fvg_v z t ≤ a ∧ a ≤ t ∧
    ¬ ∃ t', fvg_IsCT z t' ∧ b < fvg_v z t' ∧ t' < c ∧ fvg_v z t' < fvg_v z t ∧ t < t'

/-- The path `t ↦ f(t)` of `f ∈ C([0,2], ℝ²)`, extended constantly outside `[0,2]`. -/
def fvg_path (f : fvx_E 2) : ℝ → ℝ × ℝ := fun t => fvx_ev two_pos t f

/-! ## Discrete data -/

/-- `Zⁿ` (GMS `Zfull`). -/
def fvg_Zn (n : ℕ) (X : Seq) : ℝ → ℝ × ℝ := Zfull n X

/-- `𝒯_n = {(i-1)/n : X_i = F, 1 ≤ i ≤ 2n}`. -/
def fvg_Tn (n : ℕ) (X : Seq) : Set ℝ :=
  {t | ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 * n ∧ X i = .flex ∧ t = ((i : ℝ) - 1) / n}

/-- Discrete direction at `t = (i-1)/n`: the type of the burger at `φ(i)`. -/
def fvg_DDir (n : ℕ) (X : Seq) (t : ℝ) (b : Burger) : Prop :=
  ∃ i m : ℤ, t = ((i : ℝ) - 1) / n ∧ X i = .flex ∧ IsMatch X m i ∧ X m = .burger b

open Classical in
/-- `i_n`: right endpoint of the maximal flexible-order interval in `nI`, `I = (b,c)`,
containing `na`; `⌊na⌋` if none exists. -/
def fvg_iMax (n : ℕ) (X : Seq) (b c a : ℝ) : ℝ :=
  if h : ∃ m i : ℤ, IsMaxFT n X b c m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i then
    ((h.choose_spec.choose : ℤ) : ℝ) else (⌊a * n⌋ : ℝ)

/-- Admissible sequences of item 2: `t_j ∈ 𝒯_{n_j}`, `n_j ↑ ∞`, `t_j → t`,
`liminf (t_j - v_{Z^{n_j}}(t_j)) > 0`. -/
def fvg_GoodSeq (Xs : ℕ → Seq) (nj : ℕ → ℕ) (tj : ℕ → ℝ) (t : ℝ) : Prop :=
  StrictMono nj ∧ (∀ j, tj j ∈ fvg_Tn (nj j) (Xs (nj j))) ∧ Tendsto tj atTop (𝓝 t) ∧
    ∃ δ > 0, ∀ᶠ j in atTop, δ ≤ tj j - fvg_v (fvg_Zn (nj j) (Xs (nj j))) (tj j)

/-! ## Statement of Theorem 1.2 (`thm:finite-cones`) -/

/-- The five assertions of Theorem 1.2 for a realization: words `Xs n`, limit path `z`. -/
def fvg_Items (Q : Set ℝ) (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ) : Prop :=
  -- (1) uniform convergence on `[0,2]`
  (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2, dist (fvg_Zn n (Xs n) t) (z t) < ε) ∧
  -- (2) the cone times (including 2) are exactly the limits of admissible sequences
  (∀ t : ℝ, (t ∈ Ioc (0 : ℝ) 2 ∧ (fvg_IsCT z t ∨ t = 2)) ↔
    ∃ nj tj, fvg_GoodSeq Xs nj tj t) ∧
  -- (3) convergence of `v`, `u` and of the directions
  (∀ nj tj t, fvg_GoodSeq Xs nj tj t →
    Tendsto (fun j => fvg_v (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop (𝓝 (fvg_v z t)) ∧
    Tendsto (fun j => fvg_u (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop (𝓝 (fvg_u z t)) ∧
    ∀ᶠ j in atTop, ∀ b, fvg_DDir (nj j) (Xs (nj j)) (tj j) b → fvg_Dir z t b) ∧
  -- (4) maximal intervals (`b ∈ Q ∪ {0}`, `c ∈ Q ∪ {2}`, `I ≠ (0,2)`)
  (∀ b c a : ℝ, b ∈ insert 0 Q → c ∈ insert 2 Q → 0 ≤ b → c ≤ 2 → ¬ (b = 0 ∧ c = 2) →
    a ∈ Q → b < a → a < c →
    (∃! t, fvg_MaxCT z b c a t) ∧
    ∀ t, fvg_MaxCT z b c a t → Tendsto (fun n => fvg_iMax n (Xs n) b c a / n) atTop (𝓝 t)) ∧
  -- (5) first times
  (∀ a r : ℝ, a ∈ Q → r ∈ Q → a ∈ Ioo (0 : ℝ) 2 → r ∈ Ioo (0 : ℝ) 2 →
    Tendsto (fun n => tauDisc n a r (Xs n)) atTop (𝓝 ((fvg_tau z 2 a r : ℝ) : EReal)) ∧
    fvg_tau z 2 a r < 2)

/-- The conclusion of **Theorem 1.2**: a coupling of `Xⁿ ~ ℚ_n` and a duration-two correlated
quadrant excursion such that `fvg_Items` holds almost surely. -/
def fvg_Thm12 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (Q : Set ℝ) :
    Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (Xs : ℕ → Ω → Seq) (e : Ω → fvx_E 2), (∀ n, Measurable (Xs n)) ∧ Measurable e ∧
      (∀ n, P.map (Xs n) = (mu p)[|EmptyEvent n]) ∧
      fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos (P.map e) ∧
      ∀ᵐ ω ∂P, fvg_Items Q (fun n => Xs n ω) (fvg_path (e ω))

/-- The backwards normalization `R f (s) = 2^{-1/2} f(2(1-s))`, `C([0,2]) → C([0,1])`
(so that `fvt_W n X = R (fvf_Zn2 n X)`). -/
def fvg_R (f : fvx_E 2) : fvx_E 1 :=
  ⟨fun s => (√2)⁻¹ • fvx_ev two_pos (2 * (1 - (s : ℝ))) f, by unfold fvx_ev; fun_prop⟩

/-! ## Stopping functionals and post-`σ` increment paths -/

/-- `σ` is a stopping functional of the canonical filtration on `C([0,2], ℝ²)`
(measurable, Galmarino's test). -/
def fvg_IsStop (σ : fvx_E 2 → ℝ) : Prop :=
  Measurable σ ∧ ∀ (f g : fvx_E 2) (s : ℝ), σ f ≤ s →
    (∀ t ∈ Icc (0 : ℝ) s, fvx_ev two_pos t f = fvx_ev two_pos t g) → σ g = σ f

/-- A path of `PathL` stopped at time `h` (and frozen at `w 0` for negative times). -/
def fvg_stop (h : ℝ) (w : PathL) : PathL := ⟨fun s => w (max 0 (min s h)), by fun_prop⟩

/-- The post-`σ` increment path `s ↦ f(σ + s) - f(σ)` on `[0,h]` (stopped at `h`, `0` for
`s ≤ 0`). -/
def fvg_post (σ h : ℝ) (f : fvx_E 2) : PathL :=
  ⟨fun s => fvx_ev two_pos (σ + max 0 (min s h)) f - fvx_ev two_pos σ f, by
    unfold fvx_ev; fun_prop⟩

namespace Imported

/-- **Strong Markov property and local absolute continuity of the correlated quadrant
excursion** (classical; Doob h-transforms of killed Brownian motion: Doob 1957; Revuz–Yor,
*Continuous Martingales and Brownian Motion*, VIII §3 and Ex. VIII.3.19; the space–time Doob
transform describing the excursion is the one of FV §2, l.480–585).

Let `μ` be the correlated quadrant excursion law of duration `2` (`fvx_IsExcD`; the wedge
excursion is that of standard planar BM with generator `Δ/2`, transported by the whitening map,
so the underlying motion is the `Σ`-correlated BM `IsCorrBM P p`). Let `σ` be a stopping
functional with `δ ≤ σ` and `σ + h ≤ 2 - δ` (`δ, h > 0`). By the strong Markov property at `σ`,
the conditional law of `(f(σ+s) - f(σ))_{s ≤ h}` given `ℱ_σ` is that of the killed BM from
`f(σ) ∈ D` transformed by the space–time harmonic function `ψ(2 - σ - s, ·)`; its density on
`[0,h]` with respect to the `Σ`-BM is `1{stay in D} ψ(2-σ-h, ·)/ψ(2-σ, f(σ))`, finite because
the remaining time is at least `δ`. Hence the law of the post-`σ` increment path is absolutely
continuous with respect to the law of the `Σ`-BM stopped at `h`. We state the consequence used:
every property `Φ` holding almost surely for the stopped `Σ`-BM (on any probability space) holds
almost surely for the post-`σ` increment path. (No measurability of `Φ` is needed: apply the
hypothesis on the canonical space.) -/
def ExcStrongMarkovAC : Prop :=
  ∀ (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (μ : Measure (fvx_E 2)),
    IsProbabilityMeasure μ → fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 2 two_pos μ →
    ∀ (σ : fvx_E 2 → ℝ) (δ h : ℝ), 0 < δ → 0 < h → fvg_IsStop σ →
      (∀ f, δ ≤ σ f ∧ σ f + h ≤ 2 - δ) →
      ∀ Φ : PathL → Prop,
        (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
          ∀ Z : Ω → PathL, IsCorrBM P p Z → ∀ᵐ ω ∂P, Φ (fvg_stop h (Z ω))) →
        ∀ᵐ f ∂μ, Φ (fvg_post (σ f) h f)

/-- **Skorokhod representation with transfer of the underlying variables** (Skorokhod 1956;
Dudley–Wichura; Kallenberg, *Foundations of Modern Probability*, 2nd ed., Thm 4.30 and the
transfer Thm 6.10; Billingsley, *Convergence of Probability Measures*, Thm 6.7).

Let `S`, `M` be Polish, `ν_n` probability measures on a standard Borel space `A`
(here `A = Seq`), `G_n : A → S` and `K_{k,n} : A → M` measurable, `μ` a probability measure on
`S` and `K_k : S → M` Borel. Suppose that for every `k` the joint laws of
`(G_n, K_{0,n}, …, K_{k-1,n})` under `ν_n` converge weakly to the law of
`(x, K_0(x), …, K_{k-1}(x))` under `μ`. Then there is a probability space carrying `Xₙ ~ ν_n`
and `ξ ~ μ` with `G_n(X_n) → ξ` and `K_{k,n}(X_n) → K_k(ξ)` almost surely for all `k`.
(Finite-dimensional convergence plus coordinatewise tightness give weak convergence on the
Polish space `S × M^ℕ`; apply Skorokhod there and transfer the `X_n` by regular conditional
distributions.) -/
def SkorokhodTransfer : Prop :=
  ∀ (S M : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    (ν : ℕ → Measure Seq) (G : ℕ → Seq → S) (K : ℕ → ℕ → Seq → M) (μ : Measure S)
    (Kl : ℕ → S → M),
    (∀ n, IsProbabilityMeasure (ν n)) → IsProbabilityMeasure μ →
    (∀ n, Measurable (G n)) → (∀ k n, Measurable (K k n)) →
    (∀ k : ℕ, ∃ ρ : Measure (S × (Fin k → M)), IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = μ ∧
      ρ {z | z.2 ≠ fun i : Fin k => Kl i z.1} = 0 ∧
      ∀ F : S × (Fin k → M) →ᵇ ℝ,
        Tendsto (fun n => ∫ X, F (G n X, fun i => K i n X) ∂(ν n)) atTop (𝓝 (∫ z, F z ∂ρ))) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ (Xs : ℕ → Ω → Seq) (ξ : Ω → S), (∀ n, Measurable (Xs n)) ∧ Measurable ξ ∧
        (∀ n, P.map (Xs n) = ν n) ∧ P.map ξ = μ ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => G n (Xs n ω)) atTop (𝓝 (ξ ω)) ∧
          ∀ k, Tendsto (fun n => K k n (Xs n ω)) atTop (𝓝 (Kl k (ξ ω)))

end Imported

end FV
