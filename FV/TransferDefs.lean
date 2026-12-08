import FV.CompletionDefs
import FV.BrownianExcQuad
import FV.BrownianMeasure

/-!
# FV §12–§13: definitions and statements (results 46, 47, 48, eq. `fv-end-errors`)

Source: `source/finite_volume_proof_reviewed.tex`, §12 (l.4479-4661) and §13 (l.4662-4823);
`source/FV_PLAN.md` results 46, 47, 48.

This file fixes the objects of §12–§13 and records the statements as `Prop`s
(`fvt_Stmt46`, `fvt_Stmt47`, `fvt_Stmt48`, `fvt_StmtEndErr`), so that the chunks for §14–§17
can take result 48 as a hypothesis. Proofs are in `FV/Transfer*.lean` (top `FV/Transfer.lean`).

## Objects

* Path space `C([0,1], ℝ²)` is `fvx_E 1` (= `GMS.FK2.PathU`); `fvx_ev one_pos t w` is `w(t)`.
* `fvt_W n X` (eq. `fv-backwards-normalization`): `W_n(s) = (2n)^{-1/2} D(2n(1-s))`, built from
  the GMS rescaled path `ZnPath (2n) X 1` (whose value at `t` is `(2n)^{-1/2} D(2nt)`,
  `GMS.ZnPath_apply`, with `D = Dint X` the linearly interpolated identified count `(d, d*)`).
* `fvt_B N X` (eq. `fv-backward-block`, with `b = 0`): the normalized backwards path of the word
  `X_{-N} ⋯ X_{-1}`, `B(s) = N^{-1/2}(D(-1-Ns) - D(-1))`; under `ℰ_N^l = fve_E ξ ε₁ N l` this is
  the "rescaled backwards path under `ℰ_N^l`" of Prop. `ed-full-ac`.
* `fvt_Q p n = μ_p(· | E_n)`, `E_n = GMS.FK2.EmptyEvent n` (the empty-word law `ℚ_n`).
* `fvt_IsE p hp0 hp1 E`: `E` is the correlated quadrant excursion of duration one
  (`fvx_IsExcD` for the whitening map and the open quadrant; unique by `fvx_IsExcD_unique`).
  Its existence is *not* constructed in the library, so statements quantify over such `E`.
* Weak convergence of laws of (possibly non-measurable-looking) maps is phrased through
  bounded continuous test functions (`fvt_ConvTo`), and tightness through compact sets
  (`fvt_TightAlong`); this avoids `Measure.map` junk values.

## Marks (Prop. `fv-transfer`, second part)

A window is a triple `(a₀, b₀, x)` with `0 < a₀ < x < b₀ < 1` (`fvt_WinOK`). A *mark* is a triple
`(s, t, d) ∈ ℝ³`: the endpoints and direction (`d = 1`: first coordinate / hamburger type,
`d = 2`: second coordinate / cheeseburger type) of the maximal interval of the window containing
`x`; the dummy value is `(0,0,0)`. For a set of candidate triples, `fvt_markOf` takes the smallest
left endpoint, the largest right endpoint and the direction of a candidate realizing both (for
laminar families, the maximal interval containing `x`):
* continuum (`fvt_contMark`): forward cone intervals `[s,t]` of `w`
  (`w(u) ≥ w(s)` coordinatewise on `[s,t]`, and coordinate `d` of `w` agrees at `s` and `t`) with
  `a₀ < s ≤ x ≤ t < b₀`;
* discrete (`fvt_flexMark`): flexible orders `X_b = F`, `1 ≤ a < b ≤ 2n`, `φ(b) = a`, in backwards
  normalized time `[1 - b/(2n), 1 - (a-1)/(2n)]`, direction by the type of the burger `X_a`,
  with the same window condition.

Deviations (documented): only finite families of windows (`Fin k`); the paper's countable case
follows by the product topology and is not stated. Mark convergence is stated as: the joint laws
converge to a law `ν` whose first marginal is `P` and which is carried by the graph of the
continuum mark map (the paper's formulation in its proof).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal Classical

noncomputable section

namespace FV

/-! ## Path-space objects -/

/-- The affine reparametrization `s ↦ c + d s`, clamped to `[-1,1]`. -/
def fvt_lin (c d : ℝ) : C(Icc (0 : ℝ) 1, Icc (-1 : ℝ) 1) :=
  ⟨fun s => projIcc (-1) 1 (by norm_num) (c + d * s), by fun_prop⟩

/-- **`W_n`** (eq. `fv-backwards-normalization`): `W_n(s) = (2n)^{-1/2} D(2n(1-s))`. -/
def fvt_W (n : ℕ) (X : Seq) : fvx_E 1 := (GMS.ZnPath (2 * n) X 1).comp (fvt_lin 1 (-1))

/-- **The backwards block path** (eq. `fv-backward-block` with `b = 0`):
`B(s) = N^{-1/2}(D(-1-Ns) - D(-1))`, the rescaled backwards path of `X_{-N} ⋯ X_{-1}`. -/
def fvt_B (N : ℕ) (X : Seq) : fvx_E 1 :=
  (GMS.ZnPath N (Sheffield.Proved.VC.shiftBy (-1) X) 1).comp (fvt_lin 0 (-1))

/-- The empty-word law `ℚ_n = μ_p(· | E_n)`. -/
def fvt_Q (p : unitInterval) (n : ℕ) : Measure Seq := (mu p)[|GMS.FK2.EmptyEvent n]

/-- `E` is the correlated quadrant excursion law of duration one. -/
def fvt_IsE (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (E : Measure (fvx_E 1)) : Prop :=
  fvx_IsExcD (fvx_whiteH p hp0 hp1) (fvx_omega p) 1 one_pos E

/-- Weak convergence of the laws of `f j` under `μ j` to `P` (bounded continuous test
functions). -/
def fvt_ConvTo {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
    (μ : ℕ → Measure Ω) (f : ℕ → Ω → S) (P : Measure S) : Prop :=
  ∀ F : S →ᵇ ℝ, Tendsto (fun j => ∫ ω, F (f j ω) ∂(μ j)) atTop (𝓝 (∫ s, F s ∂P))

/-- Tightness of the laws of `f j` under `μ j`. -/
def fvt_TightAlong {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    (μ : ℕ → Measure Ω) (f : ℕ → Ω → S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set S, IsCompact K ∧ ∀ j, μ j {ω | f j ω ∉ K} ≤ ENNReal.ofReal ε

/-! ## Marks -/

/-- A window `(a₀, b₀, x)` with `0 < a₀ < x < b₀ < 1`. -/
def fvt_WinOK (w : ℝ × ℝ × ℝ) : Prop := 0 < w.1 ∧ w.1 < w.2.2 ∧ w.2.2 < w.2.1 ∧ w.2.1 < 1

/-- The mark of a set of candidate triples `(s, t, d)`: smallest left endpoint, largest right
endpoint, direction of a candidate realizing both (`2` if none does with `d = 1`); dummy
`(0,0,0)` if there is no candidate. -/
def fvt_markOf (C : Set (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  if C.Nonempty then
    (sInf (Prod.fst '' C), sSup ((fun c => c.2.1) '' C),
      if (sInf (Prod.fst '' C), sSup ((fun c => c.2.1) '' C), (1 : ℝ)) ∈ C then 1 else 2)
  else 0

/-- `[s,t]` is a forward cone interval of `w` with direction `d ∈ {1,2}`: `w(u) ≥ w(s)`
coordinatewise on `[s,t]`, and coordinate `d` agrees at the two endpoints. -/
def fvt_FwdCone (w : fvx_E 1) (s t d : ℝ) : Prop :=
  s < t ∧ (∀ u ∈ Icc s t, (fvx_ev one_pos s w).1 ≤ (fvx_ev one_pos u w).1 ∧
      (fvx_ev one_pos s w).2 ≤ (fvx_ev one_pos u w).2) ∧
    ((d = 1 ∧ (fvx_ev one_pos s w).1 = (fvx_ev one_pos t w).1) ∨
      (d = 2 ∧ (fvx_ev one_pos s w).2 = (fvx_ev one_pos t w).2))

/-- The window condition `a₀ < s ≤ x ≤ t < b₀` on a candidate. -/
def fvt_inWin (win : ℝ × ℝ × ℝ) (c : ℝ × ℝ × ℝ) : Prop :=
  win.1 < c.1 ∧ c.1 ≤ win.2.2 ∧ win.2.2 ≤ c.2.1 ∧ c.2.1 < win.2.1

/-- **Continuum mark**: the maximal forward cone interval of `w` in the window containing `x`. -/
def fvt_contMark (w : fvx_E 1) (win : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  fvt_markOf {c | fvt_inWin win c ∧ fvt_FwdCone w c.1 c.2.1 c.2.2}

/-- The backwards-normalized flexible-order intervals of the closed word `X_1 ⋯ X_{2n}`. -/
def fvt_flexCand (n : ℕ) (X : Seq) : Set (ℝ × ℝ × ℝ) :=
  {c | ∃ a b : ℤ, 1 ≤ a ∧ a < b ∧ b ≤ 2 * (n : ℤ) ∧ X b = .flex ∧ phi X b = some a ∧
    c = (1 - (b : ℝ) / (2 * n), 1 - ((a : ℝ) - 1) / (2 * n),
      if X a = .burger .H then 1 else 2)}

/-- **Discrete mark**: the maximal flexible-order interval in the window containing `x`. -/
def fvt_flexMark (n : ℕ) (X : Seq) (win : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  fvt_markOf {c | fvt_inWin win c ∧ c ∈ fvt_flexCand n X}

/-! ## Statements -/

/-- **Lemma `ed-mark-transfer`** (result 47, l.4570), measure form. `μ n` are the reference
joint laws (of `(A_n,B_n)` under `P_n`), converging to the law of `(A, F(A))` (`ρ` the law of
`A`, `F` Borel); `κ n` are the joint laws under `Q_n`; for every `ε > 0` there are sub-measures
`G n ≤ κ n`, `G n ≤ C_ε μ n` of mass `≥ 1-ε`. Then the `κ n` are tight and every subsequential
limit is carried by the graph of `F`. (The paper's extra hypothesis "`A_n` tight under `Q_n`" is
not needed.) -/
def fvt_Stmt47 : Prop :=
  ∀ (S T : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ κ : ℕ → ProbabilityMeasure (S × T)) (ρ : ProbabilityMeasure S) (F : S → T), Measurable F →
    Tendsto μ atTop (𝓝 (ρ.map fun a => (a, F a))) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ≥0, ∀ n, ∃ G : Measure (S × T), G ≤ κ n ∧
      ENNReal.ofReal (1 - ε) ≤ G univ ∧ G ≤ (C : ℝ≥0∞) • (μ n : Measure (S × T))) →
    IsTightMeasureSet (range fun n => (κ n : Measure (S × T))) ∧
    ∀ (φ : ℕ → ℕ) (κl : ProbabilityMeasure (S × T)), StrictMono φ → Tendsto (κ ∘ φ) atTop (𝓝 κl) →
      (κl : Measure (S × T)) {z | z.2 ≠ F z.1} = 0

/-- **Proposition `ed-full-ac`** (result 46, l.4524): every subsequential limit `P` of the
rescaled backwards path under `ℰ_N^l` (`N → ∞`, admissible `l`) satisfies: for each `q > 0`
there is `M ≤ P` of mass `≥ 1 - q` with `M ≤ C_q E`, `C_q` uniform over the subsequence and the
boundary lengths. (Here "subsequential limit" is taken along any sequence `(N_j, l_j)` with
`N_j → ∞`, which is what the mixture argument of §13 uses.) -/
def fvt_Stmt46 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (ξ ε₀ ε₁ : ℝ) : Prop :=
  ∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E → ∀ q : ℝ, 0 < q → ∃ C : ℝ≥0,
    ∀ (N l : ℕ → ℕ), Tendsto N atTop atTop → (∀ j, fve_lOK ξ ε₀ (N j) (l j)) →
    ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => (mu p)[|fve_E ξ ε₁ (N j) (l j)]) (fun j => fvt_B (N j))
        (P : Measure (fvx_E 1)) →
      ∃ M : Measure (fvx_E 1), M ≤ P ∧ ENNReal.ofReal (1 - q) ≤ M univ ∧ M ≤ (C : ℝ≥0∞) • E

/-- **Equation `fv-end-errors`** (l.4745): for `ξ < 1`, `r_n = ⌊n^ξ⌋`, every `η > 0` and `A`,
`P[max_{j ≤ r_n+2} |D(j)| + max_{j ≤ r_n+2} |D(2n-j) - D(2n)| > η√n] = O(n^{-A})`. -/
def fvt_StmtEndErr (p : unitInterval) (ξ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ A : ℝ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    (mu p {X | ∃ j k : ℕ, j ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 ∧ k ≤ ⌊(n : ℝ) ^ ξ⌋₊ + 2 ∧
      η * √(n : ℝ) < ‖GMS.Dint X j‖ +
        ‖GMS.Dint X (2 * (n : ℤ) - k) - GMS.Dint X (2 * (n : ℤ))‖}).toReal ≤
      C * (n : ℝ) ^ (-A)

/-- **Proposition `fv-transfer`** (result 48, l.4675). For the correlated quadrant excursion
`E` of duration one:
1. the laws of `W_n` under `ℚ_n` are tight on `C([0,1],ℝ²)`;
2. every subsequential limit `P` is absolutely continuous with respect to `E`;
3. for every finite family of windows and every subsequence along which `W_n ⇒ P`, the joint
   laws of `W_n` and the discrete marks (maximal flexible-order intervals) converge to a law `ν`
   with first marginal `P`, carried by the graph of the continuum marks (maximal forward cone
   intervals). -/
def fvt_Stmt48 (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : Prop :=
  ∀ E : Measure (fvx_E 1), fvt_IsE p hp0 hp1 E →
    fvt_TightAlong (fvt_Q p) fvt_W ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j)) (P : Measure (fvx_E 1)) →
      (P : Measure (fvx_E 1)) ≪ E) ∧
    (∀ (k : ℕ) (win : Fin k → ℝ × ℝ × ℝ), (∀ i, fvt_WinOK (win i)) →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure (fvx_E 1),
      fvt_ConvTo (fun j => fvt_Q p (φ j)) (fun j => fvt_W (φ j)) (P : Measure (fvx_E 1)) →
      ∃ ν : ProbabilityMeasure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ)),
        fvt_ConvTo (fun j => fvt_Q p (φ j))
          (fun j X => (fvt_W (φ j) X, fun i => fvt_flexMark (φ j) X (win i)))
          (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ))) ∧
        (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ))).map Prod.fst = P ∧
        (ν : Measure (fvx_E 1 × (Fin k → ℝ × ℝ × ℝ)))
          {z | z.2 ≠ fun i => fvt_contMark z.1 (win i)} = 0)

end FV
