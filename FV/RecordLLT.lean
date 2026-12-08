import GMSFK2

/-!
# FV results 14 (`renewal_bridge`) and 15 (`renewal_cutoff_LLT`)

Source: `source/finite_volume_proof_reviewed.tex`, l.1195-1515 (renewal bridge / cutoff local
limit theorem for the hamburger-record walk).

## Main statements
* `FV.renewal_bridge`: uniformly over admissible `(k,l)` with `k/m² ∈ [S₀,S₁]` (`S₀ > 0`),
  `|l/m| ≤ V₀`, parity `k + l + m` even, the conditional expectation of a 1-Lipschitz bounded
  functional `F` of the rescaled path `P_m` (restricted to `[0,T]`) given
  `(J_m^H, L_m^H) = (k,l)` is within `ε` of `∫ F(Q_{k/m², l/m})`, for all large `m`.
* `FV.renewal_cutoff_LLT`: uniformly over `k ≥ 1`, `k/m² ≤ S`, `|l|/m ≤ V`, parity, `a ≤ Bm`,
  `m³ P(J_m^H = k, L_m^H = l, N^C(J_m^H) ≤ a) = g_{a/m}(k/m², l/m) + o(1)`.

## Premises
* Standard project premises `Imported.SheffieldCoupling`, `Imported.LevelCross`,
  `Imported.HitJointLaw`, `Imported.DoneyLLT` (already used by `JH_local`, `conv_upper`).
* One new classical premise `FV.Imported.FirstPassageBridgePrefix` (Williams path decomposition /
  Brownian first-passage bridge prefix density, eq. `renewal-prefix-density`).
  The fact that the 3D bridge radius does not vanish before time `s` is *derived* from it
  (`fvb_Q_noHit`), not assumed.
* `renewal_cutoff_LLT` takes the explicit hypothesis `hNoAtom`
  (`max_{[0,s]} V` has no atoms under `Q_{s,v}`). This is a claim of the paper (l.1437-1470) that
  is NOT proved here; it is an open obligation of the formalization.

## Deviations from the paper
* The local limit theorem is used in the corrected parity form of `JH_local` (factor
  `2·1{k+l+m even}`), so `g = 2 gJL` and all statements are restricted to even `k + l + m`
  (off-parity probabilities vanish, `qJL_parity`).
* Weak convergence on path space is expressed, as project-wide, by 1-Lipschitz bounded
  functionals on `C([0,T], ℝ²)` for every `T > 0`; paths are extended constantly after the
  terminal time.
* The Brownian bridge law `Q_{s,v}` is given by the explicit construction `fvb_Q` from four
  independent standard Brownian motions (3D Brownian bridge radius and an independent scalar
  bridge); the theorems hold for every such quadruple.
* The cutoff statement is proved with an explicit `hNoAtom` hypothesis (see above).
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped Classical ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ## Definitions -/

/-- Clamp to `[0,1]`. -/
def fvb_clamp (x : ℝ) : ℝ := max 0 (min x 1)

/-- FV's `D(j)`: the resolved (flexible orders replaced by their matches) burger-count vector of
the first `j` backwards symbols, `D(j) = (D^H(j), D^C(j)) = (RW X .H j, RW X .C j)`. -/
def fvb_D (X : Seq) (j : ℕ) : ℝ × ℝ := ((RW X .H j : ℝ), (RW X .C j : ℝ))

/-- The path `u ↦ m^{-1} D(m² u ∧ J)` (linear interpolation of `D`, stopped at the lattice time
`J`, constant afterwards; for `u ≤ 0` it is `0`). FV's `P_m` is `fvb_path X m (JH X m)`, and the
path stopped at the `r`-th hamburger record is `fvb_path X m (JH X r)`. -/
def fvb_path (X : Seq) (m J : ℕ) (u : ℝ) : ℝ × ℝ :=
  ((m : ℝ)⁻¹) • ∑ k ∈ Finset.range J,
    fvb_clamp ((m : ℝ) ^ 2 * u - k) • (fvb_D X (k + 1) - fvb_D X k)

/-- Path space on the time interval `[0,T]` (uniform metric). -/
abbrev fvb_Path (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)

/-- Restriction of a path `ℝ → ℝ²` to `[0,T]` (junk value `0` if the path is not continuous). -/
def fvb_toPath (T : ℝ) (f : ℝ → ℝ × ℝ) : fvb_Path T :=
  if h : Continuous f then ⟨fun t => f t, h.comp continuous_subtype_val⟩ else 0

/-- FV's inventory Brownian motion `w(t) = (U(t), V(t))`, `t ≥ 0`, as the limit of `m^{-1} D(m² t)`
in the Skorokhod coupling: `w(t) = −Z(−t)` coordinatewise (`Z = ZB B p`). -/
def fvb_w {Ω : Type*} (B : Fin 4 → ℝ≥0 → Ω → ℝ) (p : unitInterval) (ω : Ω) (t : ℝ) : ℝ × ℝ :=
  (-crd .H (ZB B p ω (-t)), -crd .C (ZB B p ω (-t)))

/-- `τ_a = inf {u ≥ 0 : U(u) ≥ a}` for a path `f = (U, V)` (junk `0` if never). -/
def fvb_tau (a : ℝ) (f : ℝ → ℝ × ℝ) : ℝ := sInf {u | 0 ≤ u ∧ a ≤ (f u).1}

/-- The path stopped at `τ_a`. -/
def fvb_stop (a : ℝ) (f : ℝ → ℝ × ℝ) (u : ℝ) : ℝ × ℝ := f (min u (fvb_tau a f))

/-- `u ∧ s`, clamped at `0`. -/
def fvb_cl (s u : ℝ) : ℝ := max 0 (min u s)

/-- Standard Brownian bridge on `[0,s]` built from a Brownian motion `W`, constant after `s`:
`β(u) = W(u ∧ s) − ((u ∧ s)/s) W(s)`. -/
def fvb_br {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  W (fvb_cl s u).toNNReal ω - (fvb_cl s u / s) * W s.toNNReal ω

/-- The radius `|B^{(3)}(u)|` of the three-dimensional Brownian bridge of covariance `σ² I`
from `(1,0,0)` to `0` in time `s` (`σ² = sig2 p = (1−p)/2`). -/
def fvb_R {Ω : Type*} (p : unitInterval) (W : Fin 4 → ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  √((1 - fvb_cl s u / s + √(sig2 p) * fvb_br (W 0) s ω u) ^ 2 +
    (√(sig2 p) * fvb_br (W 1) s ω u) ^ 2 + (√(sig2 p) * fvb_br (W 2) s ω u) ^ 2)

/-- **The Brownian first-passage bridge `Q_{s,v}`** (eq. `renewal-Brownian-bridge`):
`U = 1 − |B^{(3)}|`, `V = ρ U + W̃`, where `W̃` is a Brownian bridge of variance
`σ²(1−ρ²) = sigt2 p` from `0` to `v − ρ` in time `s` (`ρ = cJL p = p/(1−p)`), built from the
fourth Brownian motion; extended constantly after `s`. -/
def fvb_Q {Ω : Type*} (p : unitInterval) (W : Fin 4 → ℝ≥0 → Ω → ℝ) (s v : ℝ) (ω : Ω) (u : ℝ) :
    ℝ × ℝ :=
  (1 - fvb_R p W s ω u,
    cJL p * (1 - fvb_R p W s ω u) +
      ((v - cJL p) * (fvb_cl s u / s) + √(sigt2 p) * fvb_br (W 3) s ω u))

/-- `M = max_{0 ≤ u ≤ s} V(u)`. -/
def fvb_maxV (s : ℝ) (f : ℝ → ℝ × ℝ) : ℝ := sSup ((fun u => (f u).2) '' Icc 0 s)

/-- The cutoff kernel `g_b(s,v) = g(s,v) Q_{s,v}[M ≤ b]` (eq. `renewal-cutoff-kernel`), with
`g = 2 gJL`, and `g_b(s,v) = 0` for `s ≤ 0`. -/
def fvb_gcut {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (P₂ : Measure Ω)
    (W : Fin 4 → ℝ≥0 → Ω → ℝ) (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 then 2 * gJL p z * (P₂ {ω | fvb_maxV z.1 (fvb_Q p W z.1 z.2 ω) ≤ b}).toReal else 0

/-- `max_{0 ≤ i ≤ N} |D(i)|` (sup norm on `ℝ²`). -/
def fvb_maxD (X : Seq) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i => ‖fvb_D X i‖

/-- `max_{u ∈ [0,T]} V(u)` for a path on `[0,T]` (`0` if `T < 0`). -/
def fvb_maxVP {T : ℝ} (f : fvb_Path T) : ℝ := sSup (range fun u => (f u).2)

/-- The conditional expectation `E[G(X) | (J_m^H, L_m^H) = (k,l)]`. -/
def fvb_condE (p : unitInterval) (m k : ℕ) (l : ℤ) (G : Seq → ℝ) : ℝ :=
  (∫ X in EJL m k l, G X ∂(mu p)) / (mu p (EJL m k l)).toReal

end FV

namespace FV.Imported

open GMS GMS.FK2 GMS.PS GMS.XA FV

/-- **Prefix density of the Brownian first-passage bridge** (eq. `renewal-prefix-density`).
Let `w = (U,V)` be the inventory Brownian motion (`fvb_w B p`, covariance `σ²[[1,ρ],[ρ,1]]`,
from four independent standard Brownian motions `B`), and let `Q_{s,v}` be the path `fvb_Q p W s v`
built from four independent standard Brownian motions `W` (a 3D Brownian bridge radius and an
independent scalar Brownian bridge). For `a ∈ (0,1)`, `s > 0`, the law of `Q_{s,v}` stopped at
`τ_a = inf{u : U(u) = a}` has density
`(1−a)^{-3} g₀((s−τ_a)/(1−a)², (v−V(τ_a))/(1−a)) / g₀(s,v)` with respect to the law of `w` stopped
at `τ_a`, where `g₀ = gJL p` is the density of `(τ_1, V(τ_1))` (`Imported.HitJointLaw`), extended
by `0` for nonpositive time. Stated for bounded Borel functionals `G` of the restriction to `[0,T]`.

This is the classical identification of the regular conditional law of a Brownian motion given
its first passage `(τ_1, V(τ_1)) = (s,v)`: by the strong Markov property at `τ_a` and Brownian
scaling the remaining passage `(τ_1 − τ_a, V(τ_1) − V(τ_a))` has density
`(1−a)^{-3} g₀(·/(1−a)², ·/(1−a))`, and the conditioned first coordinate `1 − U` is a Bessel-3
bridge from `1` to `0` (Williams' path decomposition), i.e. the radius of a 3D Brownian bridge,
while `V − ρU` is an independent Brownian motion, hence a Brownian bridge under the conditioning.
References: D. Williams, *Path decomposition and continuity of local time for one-dimensional
diffusions I*, Proc. LMS 28 (1974); Revuz–Yor, *Continuous Martingales and Brownian Motion*,
Ch. VI §3 and Ch. XI §3; Fitzsimmons–Pitman–Yor, *Markovian bridges: construction, Palm
interpretation, and splicing*, Seminar on Stochastic Processes 1992 (1993); Biane–Yor (1987).
The paper (l.1309-1336) sketches exactly this derivation from the killed heat kernel. -/
def FirstPassageBridgePrefix : Prop :=
  ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 / 2 →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 4 → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (B i) P) →
    iIndepFun (fun i ω => fun t => B i t ω) P →
  ∀ {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ), (∀ i, IsBrownianReal (W i) P₂) →
    iIndepFun (fun i ω => fun t => W i t ω) P₂ →
  ∀ (s v a T : ℝ), 0 < s → 0 < a → a < 1 → 0 < T →
  ∀ G : fvb_Path T → ℝ, Measurable G → (∃ C, ∀ x, |G x| ≤ C) →
    gJL p (s, v) * ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ =
      ∫ ω, G (fvb_toPath T (fvb_stop a (fvb_w B p ω))) *
        (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w B p ω)) / (1 - a) ^ 2,
          (v - (fvb_w B p ω (fvb_tau a (fvb_w B p ω))).2) / (1 - a))) ∂P

end FV.Imported



namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

theorem fvb_JH_add {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (h : 1 ≤ JH X (r + d)) :
    1 ≤ JH X r ∧ 1 ≤ JH (shiftBy (-(JH X r : ℤ)) X) d ∧
      JH X (r + d) = JH X r + JH (shiftBy (-(JH X r : ℤ)) X) d := by
  have hE : X ∈ EJL (r + d) (JH X (r + d)) (LH X (r + d)) := ⟨h, rfl, rfl⟩
  obtain ⟨j, hj, l', h1, h2⟩ := (EJL_add_iff hX hr d hd _ _).1 hE
  obtain ⟨h11, h12, -⟩ := h1
  obtain ⟨h21, h22, -⟩ := h2
  rw [Finset.mem_Ico] at hj
  subst h12
  exact ⟨h11, h21, by omega⟩

lemma fvb_measurable_RW (b : Burger) (i : ℕ) : Measurable fun X => ((RW X b i : ℤ) : ℝ) := by
  simp only [RW, Int.cast_sub]
  exact (Sheffield.Proved.BM.measurable_walk_Y (fun s => val b s) _).sub
    (Sheffield.Proved.BM.measurable_walk_Y (fun s => val b s) _)

theorem fvb_measurable_D (i : ℕ) : Measurable fun X => fvb_D X i :=
  (fvb_measurable_RW .H i).prodMk (fvb_measurable_RW .C i)

lemma fvb_continuous_clamp : Continuous fvb_clamp :=
  continuous_const.max (continuous_id.min continuous_const)

lemma fvb_continuous_path_C (X : Seq) (m J : ℕ) : Continuous (fvb_path X m J) := by
  unfold fvb_path
  have hc := fvb_continuous_clamp
  fun_prop

lemma fvb_measurable_path_fixed (m J : ℕ) (u : ℝ) : Measurable fun X => fvb_path X m J u := by
  unfold fvb_path
  exact (Finset.measurable_sum _ fun k _ =>
    (((fvb_measurable_D (k + 1)).sub (fvb_measurable_D k)).const_smul
      (fvb_clamp ((m : ℝ) ^ 2 * u - k)))).const_smul ((m : ℝ)⁻¹)

theorem fvb_measurable_path (T : ℝ) (m r : ℕ) :
    Measurable fun X => fvb_toPath T (fvb_path X m (JH X r)) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have e : ∀ X, fvb_toPath T (fvb_path X m (JH X r)) t = fvb_path X m (JH X r) t := by
    intro X; simp [fvb_toPath, fvb_continuous_path_C]
  simp only [e]
  have key : Measurable (fun q : ℕ × Seq => fvb_path q.2 m q.1 t) :=
    measurable_from_prod_countable_right fun J => fvb_measurable_path_fixed m J t
  have hg : Measurable (fun X : Seq => (JH X r, X)) := (measurable_JH r).prodMk measurable_id
  have h3 := key.comp hg
  exact h3

lemma fvb_measurable_maxD_fixed (N : ℕ) : Measurable fun X => fvb_maxD X N := by
  unfold fvb_maxD
  exact Finset.measurable_range_sup'' (f := fun i X => ‖fvb_D X i‖)
    fun i _ => (fvb_measurable_D i).norm

theorem fvb_measurable_maxD (d : ℕ) : Measurable fun X => fvb_maxD X (JH X d) := by
  have key : Measurable (fun q : ℕ × Seq => fvb_maxD q.2 q.1) :=
    measurable_from_prod_countable_right fun J => fvb_measurable_maxD_fixed J
  have hg : Measurable (fun X : Seq => (JH X d, X)) := (measurable_JH d).prodMk measurable_id
  have h3 := key.comp hg
  exact h3

end FV



namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

lemma fvb_clamp_of_le {x : ℝ} (h : x ≤ 0) : fvb_clamp x = 0 := by
  unfold fvb_clamp; rw [min_eq_left (by linarith)]; exact max_eq_left h

lemma fvb_clamp_of_ge {x : ℝ} (h : 1 ≤ x) : fvb_clamp x = 1 := by
  unfold fvb_clamp; rw [min_eq_right h]; norm_num

lemma fvb_clamp_nonneg (x : ℝ) : 0 ≤ fvb_clamp x := le_max_left _ _

lemma fvb_clamp_le_one (x : ℝ) : fvb_clamp x ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

lemma fvb_telesc (E : ℕ → ℝ × ℝ) (x : ℝ) (n : ℕ) (hn : (n : ℝ) ≤ x) :
    ∑ i ∈ Finset.range n, fvb_clamp (x - i) • (E (i + 1) - E i) = E n - E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    rw [Finset.sum_range_succ, ih (by linarith), fvb_clamp_of_ge (by linarith), one_smul]
    abel

lemma fvb_poly_bound (E : ℕ → ℝ × ℝ) (hE0 : E 0 = 0) (x B : ℝ) (n : ℕ)
    (hB : ∀ i ≤ n, ‖E i‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, fvb_clamp (x - i) • (E (i + 1) - E i)‖ ≤ B := by
  induction n with
  | zero => simpa [hE0] using hB 0 le_rfl
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases lt_or_ge x n with hx | hx
    · rw [fvb_clamp_of_le (by linarith), zero_smul, add_zero]
      exact ih fun i hi => hB i (by omega)
    · rw [fvb_telesc E x n hx, hE0, sub_zero]
      set θ := fvb_clamp (x - n)
      have h0 := fvb_clamp_nonneg (x - n)
      have h1 := fvb_clamp_le_one (x - n)
      have e : E n + θ • (E (n + 1) - E n) = (1 - θ) • E n + θ • E (n + 1) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [e]
      calc ‖(1 - θ) • E n + θ • E (n + 1)‖ ≤ ‖(1 - θ) • E n‖ + ‖θ • E (n + 1)‖ := norm_add_le _ _
        _ = (1 - θ) * ‖E n‖ + θ * ‖E (n + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
        _ ≤ (1 - θ) * B + θ * B :=
          add_le_add (mul_le_mul_of_nonneg_left (hB n (by omega)) (by linarith))
            (mul_le_mul_of_nonneg_left (hB (n + 1) le_rfl) h0)
        _ = B := by ring

lemma fvb_D_zero (X : Seq) : fvb_D X 0 = 0 := by
  simp [fvb_D, RW_zero]

lemma fvb_D_shift (X : Seq) (J i : ℕ) :
    fvb_D X (J + i) = fvb_D X J + fvb_D (shiftBy (-(J : ℤ)) X) i := by
  simp only [fvb_D, RW_shift]
  ext <;> simp

theorem fvb_path_diff (X : Seq) (m : ℕ) {J J' : ℕ} (h : J ≤ J') (u : ℝ) :
    ‖fvb_path X m J' u - fvb_path X m J u‖ ≤ fvb_maxD (shiftBy (-(J : ℤ)) X) (J' - J) / m := by
  obtain ⟨n, rfl⟩ : ∃ n, J' = J + n := ⟨J' - J, by omega⟩
  rw [show J + n - J = n by omega]
  set X' := shiftBy (-(J : ℤ)) X
  have e : fvb_path X m (J + n) u - fvb_path X m J u = ((m : ℝ)⁻¹) •
      ∑ i ∈ Finset.range n, fvb_clamp (((m : ℝ) ^ 2 * u - J) - i) •
        (fvb_D X' (i + 1) - fvb_D X' i) := by
    unfold fvb_path
    rw [Finset.sum_range_add, smul_add, add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show J + i + 1 = J + (i + 1) by ring, fvb_D_shift X J (i + 1), fvb_D_shift X J i]
    congr 1
    · push_cast; ring_nf
    · abel
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  gcongr
  refine fvb_poly_bound _ (fvb_D_zero X') _ _ n fun i hi => ?_
  unfold fvb_maxD
  exact Finset.le_sup' (f := fun i => ‖fvb_D X' i‖) (Finset.mem_range.2 (by omega))

end FV



namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

lemma fvb_flex_matched {X : Seq} {A B : ℤ} (hF : cF (window X A B) = 0) {s : ℤ}
    (hs1 : A ≤ s) (hs2 : s ≤ B) (hs : X s = .flex) :
    ∃ l, A ≤ l ∧ l < s ∧ IsMatch X l s := by
  by_contra hc
  have hnm : ¬ ∃ l, A ≤ l ∧ l ≤ B ∧ Matched X s l := by
    rintro ⟨l, h1, h2, hm⟩
    have := Sheffield.Proved.flex_match_left hs hm
    exact hc ⟨l, h1, this.1, this⟩
  have hmem : Sym.flex ∈ (window X A B).toWord := by
    rw [Sheffield.window_toWord_eq_unmatched]
    apply List.mem_append_left
    refine List.mem_map.2 ⟨s, List.mem_filter.2 ⟨GMS.LP.mem_segIdx.2 ⟨hs1, hs2⟩, ?_⟩, hs⟩
    simp only [hs, hnm]
    decide
  have := toWord_count_flex (window X A B)
  rw [hF] at this
  exact (List.count_eq_zero.1 this) hmem

lemma fvb_isMatch_congr {X X' : Seq} {A B l s : ℤ} (h : ∀ i ∈ Finset.Icc A B, X i = X' i)
    (hl : A ≤ l) (hs : s ≤ B) (hm : IsMatch X l s) : IsMatch X' l s := by
  obtain ⟨hls, b, hb, hnot, hall⟩ := hm
  have hw : ∀ n', n' ≤ s → window X l n' = window X' l n' := fun n' hn' =>
    window_congr_Icc fun i hi => h i (by simp only [Finset.mem_Icc] at hi ⊢; omega)
  refine ⟨hls, b, ?_, ?_, fun n' h1 h2 => ?_⟩
  · rw [← h l (by simp only [Finset.mem_Icc]; omega)]; exact hb
  · rw [← hw s le_rfl]; exact hnot
  · rw [← hw n' h2.le]; exact hall n' h1 h2

lemma fvb_Y_congr {X X' : Seq} {A B : ℤ} (hF : cF (window X A B) = 0)
    (h : ∀ i ∈ Finset.Icc A B, X i = X' i) {s : ℤ} (hs1 : A ≤ s) (hs2 : s ≤ B) :
    Y X' s = Y X s := by
  have hXs := h s (Finset.mem_Icc.2 ⟨hs1, hs2⟩)
  by_cases hf : X s = .flex
  · obtain ⟨l, hl1, hl2, hm⟩ := fvb_flex_matched hF hs1 hs2 hf
    have hm' := fvb_isMatch_congr h hl1 hs2 hm
    obtain ⟨-, b, hb, -⟩ := hm
    have hb' : X' l = .burger b := by
      rw [← h l (by simp only [Finset.mem_Icc]; omega)]; exact hb
    have hf' : X' s = .flex := by rw [← hXs]; exact hf
    have hm2 : IsMatch X l s := (fvb_isMatch_congr (X := X') (X' := X)
      (fun i hi => (h i hi).symm) hl1 hs2 hm')
    rw [Sheffield.Proved.Y_flex_some X s l b hf hm2 hb,
      Sheffield.Proved.Y_flex_some X' s l b hf' hm' hb']
  · have hf' : X' s ≠ .flex := by rw [← hXs]; exact hf
    rw [Sheffield.Proved.Y_of_ne_flex X s hf, Sheffield.Proved.Y_of_ne_flex X' s hf', hXs]

theorem fvb_RW_local {n a : ℕ} {b : ℤ} {X X' : Seq} (hn : 1 ≤ n) (hX : X ∈ EJL n a b)
    (h : ∀ i ∈ Finset.Icc (-(a : ℤ)) (-1), X i = X' i) (c : Burger) {i : ℕ} (hi : i ≤ a) :
    RW X' c i = RW X c i := by
  obtain ⟨h1, h2, -⟩ := hX
  have hF : cF (window X (-(a : ℤ)) (-1)) = 0 := by
    have := cF_JH_window X hn (exists_NH_of_JH h1); rwa [h2] at this
  rw [RW_eq_sum, RW_eq_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [fvb_Y_congr hF h (by omega) (by omega)]

end FV



namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

open Sheffield.Proved.IS (proj extT proj_extT) in
lemma fvb_factor (p : unitInterval) {S T : Finset ℤ} (hST : Disjoint S T) (F : Seq → ℝ)
    (hF : ∀ X X' : Seq, (∀ i ∈ S, X i = X' i) → F X = F X')
    (H : (S → Sym) → Set Seq) (hH : ∀ v, DepOn T (H v)) :
    Integrable (fun X => if X ∈ H (proj S X) then F X else 0) (mu p) ∧
    Integrable (fun X => F X * (mu p (H (proj S X))).toReal) (mu p) ∧
    ∫ X, (if X ∈ H (proj S X) then F X else 0) ∂(mu p) =
      ∫ X, F X * (mu p (H (proj S X))).toReal ∂(mu p) := by
  set cyl : (S → Sym) → Set Seq := fun v => proj S ⁻¹' {v} with hcyl_def
  have hcyl : ∀ v, DepOn S (cyl v) := fun v X X' h => by
    have : proj S X = proj S X' := funext fun i => h i i.2
    simp only [cyl, Set.mem_preimage, Set.mem_singleton_iff, this]
  have hFe : ∀ X, F X = F (extT S (proj S X)) := fun X =>
    hF _ _ fun i hi => (proj_extT S X i hi).symm
  have e1 : (fun X => if X ∈ H (proj S X) then F X else 0) =
      fun X => ∑ v, (cyl v ∩ H v).indicator (fun _ => F (extT S v)) X := by
    funext X
    rw [Finset.sum_eq_single (proj S X)]
    · simp only [Set.indicator, cyl, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        true_and]
      rw [← hFe]
    · intro v _ hv
      simp only [Set.indicator, cyl, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      rw [ite_eq_right_iff.2]; intro h; exact absurd h fun h => hv h.1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have e2 : (fun X => F X * (mu p (H (proj S X))).toReal) =
      fun X => ∑ v, (cyl v).indicator (fun _ => F (extT S v) * (mu p (H v)).toReal) X := by
    funext X
    rw [Finset.sum_eq_single (proj S X)]
    · simp only [Set.indicator, cyl, Set.mem_preimage, Set.mem_singleton_iff, ite_true]
      rw [← hFe]
    · intro v _ hv
      simp only [Set.indicator, cyl, Set.mem_preimage, Set.mem_singleton_iff]
      rw [ite_eq_right_iff.2]; intro h; exact absurd h fun h => hv h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm1 : ∀ v, MeasurableSet (cyl v ∩ H v) := fun v =>
    (hcyl v).measurableSet.inter (hH v).measurableSet
  have hint1 : ∀ v, Integrable ((cyl v ∩ H v).indicator (fun _ => F (extT S v))) (mu p) :=
    fun v => (integrable_const _).indicator (hm1 v)
  have hint2 : ∀ v, Integrable
      ((cyl v).indicator (fun _ => F (extT S v) * (mu p (H v)).toReal)) (mu p) :=
    fun v => (integrable_const _).indicator (hcyl v).measurableSet
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact integrable_finsetSum _ fun v _ => hint1 v
  · rw [e2]; exact integrable_finsetSum _ fun v _ => hint2 v
  · rw [e1, e2, integral_finsetSum _ fun v _ => hint1 v,
      integral_finsetSum _ fun v _ => hint2 v]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator_const _ (hm1 v), integral_indicator_const _ (hcyl v).measurableSet]
    simp only [measureReal_def, indep_inter p hST (hcyl v) (hH v), ENNReal.toReal_mul, smul_eq_mul]
    ring


lemma fvb_EJL_add_iff' {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (k : ℕ) (l : ℤ) : X ∈ EJL (r + d) k l ↔ ∃ j ∈ Finset.Ico 1 k,
      X ∈ EJ r j ∧ shiftBy (-(j : ℤ)) X ∈ EJL d (k - j) (l - LH X r) := by
  rw [EJL_add_iff hX hr d hd k l]
  constructor
  · rintro ⟨j, hj, l', ⟨h1, h2, h3⟩, h4⟩
    exact ⟨j, hj, ⟨h1, h2⟩, by rw [h3]; exact h4⟩
  · rintro ⟨j, hj, ⟨h1, h2⟩, h4⟩
    exact ⟨j, hj, LH X r, ⟨h1, h2, rfl⟩, h4⟩

lemma fvb_LH_congr {r j : ℕ} {X X' : Seq} (hX : X ∈ EJ r j)
    (h : ∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) : LH X' r = LH X r := by
  have h1 : X ∈ EJL r j (LH X r) := ⟨hX.1, hX.2, rfl⟩
  exact ((depOn_EJL r j (LH X r) X X' h).1 h1).2.2

open Sheffield.Proved.IS (proj extT proj_extT) in
theorem fvb_prefix_identity (p : unitInterval) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (k : ℕ) (l : ℤ)
    (G : Seq → ℝ) (hGm : Measurable G) (hGb : ∃ C, ∀ X, |G X| ≤ C)
    (hG : ∀ (j : ℕ) (l' : ℤ) (X X' : Seq), X ∈ EJL r j l' →
      (∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) → G X' = G X) :
    ∫ X in EJL (r + d) k l, G X ∂(mu p) =
      ∫ X, G X * (if 1 ≤ JH X r ∧ JH X r < k then
        (qJL p d (k - JH X r) (l - LH X r)).toReal else 0) ∂(mu p) := by
  let S : ℕ → Finset ℤ := fun j => Finset.Icc (-(j : ℤ)) (-1)
  let F : ℕ → Seq → ℝ := fun j X => if X ∈ EJ r j then G X else 0
  let H : (j : ℕ) → (S j → Sym) → Set Seq := fun j v =>
    shiftBy (-(j : ℤ)) ⁻¹' EJL d (k - j) (l - LH (extT (S j) v) r)
  have hFloc : ∀ j X X', (∀ i ∈ S j, X i = X' i) → F j X = F j X' := by
    intro j X X' h
    simp only [F]
    have hiff := depOn_EJ r j X X' h
    by_cases hE : X ∈ EJ r j
    · rw [if_pos hE, if_pos (hiff.1 hE)]
      exact (hG j (LH X r) X X' ⟨hE.1, hE.2, rfl⟩ h).symm
    · rw [if_neg hE, if_neg (fun h' => hE (hiff.2 h'))]
  have hfac := fun j => fvb_factor p (disjoint_blocks j (k - j)) (F j) (hFloc j) (H j)
    (fun v => depOn_shift_pre j (k - j) (depOn_EJL d (k - j) _))
  have hext : ∀ j X, X ∈ EJ r j → LH (extT (S j) (proj (S j) X)) r = LH X r := fun j X hE =>
    fvb_LH_congr hE (fun i hi => (proj_extT _ X i hi).symm)
  have hL : ∀ j X, (if X ∈ H j (proj (S j) X) then F j X else 0) =
      if X ∈ EJ r j ∧ shiftBy (-(j : ℤ)) X ∈ EJL d (k - j) (l - LH X r) then G X else 0 := by
    intro j X
    by_cases hE : X ∈ EJ r j
    · have e := hext j X hE
      simp only [H, F, Set.mem_preimage, e, hE, true_and, if_true]
    · simp [F, hE]
  have hR : ∀ j X, F j X * (mu p (H j (proj (S j) X))).toReal =
      if X ∈ EJ r j then G X * (qJL p d (k - j) (l - LH X r)).toReal else 0 := by
    intro j X
    by_cases hE : X ∈ EJ r j
    · simp only [F, H, if_pos hE]
      rw [hext j X hE, mu_shift_pre p j (depOn_EJL _ _ _)]
      rfl
    · simp [F, hE]
  have hsumR : ∀ X, ∑ j ∈ Finset.Ico 1 k,
      (if X ∈ EJ r j then G X * (qJL p d (k - j) (l - LH X r)).toReal else 0) =
      G X * (if 1 ≤ JH X r ∧ JH X r < k then
        (qJL p d (k - JH X r) (l - LH X r)).toReal else 0) := by
    intro X
    by_cases hJ : 1 ≤ JH X r ∧ JH X r < k
    · rw [Finset.sum_eq_single (JH X r), if_pos ⟨hJ.1, rfl⟩, if_pos hJ]
      · intro j _ hj; rw [if_neg]; exact fun hE => hj hE.2.symm
      · intro h; exact absurd (Finset.mem_Ico.2 hJ) h
    · rw [if_neg hJ, mul_zero]
      refine Finset.sum_eq_zero fun j hj => if_neg fun hE => hJ ?_
      rw [Finset.mem_Ico] at hj
      exact ⟨hE.1, hE.2 ▸ hj.2⟩
  have hsumL : ∀ X, (∀ i, Y X i ≠ .flex) → ∑ j ∈ Finset.Ico 1 k,
      (if X ∈ EJ r j ∧ shiftBy (-(j : ℤ)) X ∈ EJL d (k - j) (l - LH X r) then G X else 0) =
      (EJL (r + d) k l).indicator G X := by
    intro X hX
    rw [Set.indicator]
    simp only [fvb_EJL_add_iff' hX hr hd k l]
    by_cases hJ : 1 ≤ JH X r ∧ JH X r < k
    · have hiff : (∃ j ∈ Finset.Ico 1 k, X ∈ EJ r j ∧
          shiftBy (-(j : ℤ)) X ∈ EJL d (k - j) (l - LH X r)) ↔
          (X ∈ EJ r (JH X r) ∧ shiftBy (-(JH X r : ℤ)) X ∈
            EJL d (k - JH X r) (l - LH X r)) := by
        constructor
        · rintro ⟨j, -, hE, hP⟩
          obtain rfl : JH X r = j := hE.2
          exact ⟨hE, hP⟩
        · intro h; exact ⟨_, Finset.mem_Ico.2 hJ, h⟩
      rw [if_congr hiff rfl rfl, Finset.sum_eq_single (JH X r)]
      · intro j _ hj; rw [if_neg]; exact fun hE => hj hE.1.2.symm
      · intro h; exact absurd (Finset.mem_Ico.2 hJ) h
    · rw [if_neg]
      · refine Finset.sum_eq_zero fun j hj => if_neg fun hE => hJ ?_
        rw [Finset.mem_Ico] at hj
        exact ⟨hE.1.1, hE.1.2 ▸ hj.2⟩
      · rintro ⟨j, hj, hE, -⟩
        rw [Finset.mem_Ico] at hj
        exact hJ ⟨hE.1, hE.2 ▸ hj.2⟩
  calc ∫ X in EJL (r + d) k l, G X ∂(mu p)
      = ∫ X, (EJL (r + d) k l).indicator G X ∂(mu p) :=
        (integral_indicator (depOn_EJL _ _ _).measurableSet).symm
    _ = ∫ X, ∑ j ∈ Finset.Ico 1 k,
          (if X ∈ H j (proj (S j) X) then F j X else 0) ∂(mu p) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_noflex p] with X hX
        rw [← hsumL X hX]
        exact Finset.sum_congr rfl fun j _ => (hL j X).symm
    _ = ∑ j ∈ Finset.Ico 1 k, ∫ X, (if X ∈ H j (proj (S j) X) then F j X else 0) ∂(mu p) :=
        integral_finsetSum _ fun j _ => (hfac j).1
    _ = ∑ j ∈ Finset.Ico 1 k, ∫ X, F j X * (mu p (H j (proj (S j) X))).toReal ∂(mu p) :=
        Finset.sum_congr rfl fun j _ => (hfac j).2.2
    _ = ∫ X, ∑ j ∈ Finset.Ico 1 k, F j X * (mu p (H j (proj (S j) X))).toReal ∂(mu p) :=
        (integral_finsetSum _ fun j _ => (hfac j).2.1).symm
    _ = _ := by
        congr 1; funext X
        rw [← hsumR X]
        exact Finset.sum_congr rfl fun j _ => hR j X

end FV



namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ## Group D -/

lemma fvb_clamp_of_le_zero {y : ℝ} (h : y ≤ 0) : fvb_clamp y = 0 := by
  unfold fvb_clamp; rw [max_eq_left]; exact (min_le_left _ _).trans h

lemma fvb_clamp_of_one_le {y : ℝ} (h : 1 ≤ y) : fvb_clamp y = 1 := by
  unfold fvb_clamp; rw [min_eq_right h]; simp




theorem continuous_fvb_path (X : Seq) (m J : ℕ) : Continuous (fvb_path X m J) := by
  unfold fvb_path
  have := fvb_continuous_clamp
  fun_prop

/-- Closed form of the interpolation sum. -/
lemma fvb_sum_formula {E : Type*} [AddCommGroup E] [Module ℝ E] (D : ℕ → E) (hD : D 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    ∑ k ∈ Finset.range J, fvb_clamp (x - k) • (D (k + 1) - D k) =
      D (min ⌊x⌋₊ J) + (if ⌊x⌋₊ < J then fvb_clamp (x - ⌊x⌋₊) • (D (⌊x⌋₊ + 1) - D ⌊x⌋₊)
        else 0) := by
  induction J with
  | zero => simp [hD]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    rcases lt_trichotomy J ⌊x⌋₊ with h | h | h
    · have hJ : ((J : ℝ) + 1) ≤ ⌊x⌋₊ := by exact_mod_cast h
      rw [fvb_clamp_of_one_le (y := x - J) (by linarith), min_eq_right h.le, min_eq_right h,
        if_neg (by omega), if_neg (by omega)]
      simp
    · subst h
      rw [min_eq_left le_rfl, min_eq_left (by omega), if_neg (lt_irrefl _), if_pos (by omega)]
      simp
    · have hJ : ((⌊x⌋₊ : ℝ) + 1) ≤ J := by exact_mod_cast h
      rw [fvb_clamp_of_le_zero (y := x - J) (by linarith), min_eq_left h.le, min_eq_left (by omega),
        if_pos h, if_pos (by omega)]
      simp


lemma fvb_path_eq (X : Seq) (m J : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    fvb_path X m J u = ((m : ℝ)⁻¹) • (fvb_D X (min ⌊(m : ℝ) ^ 2 * u⌋₊ J) +
      (if ⌊(m : ℝ) ^ 2 * u⌋₊ < J then fvb_clamp ((m : ℝ) ^ 2 * u - ⌊(m : ℝ) ^ 2 * u⌋₊) •
        (fvb_D X (⌊(m : ℝ) ^ 2 * u⌋₊ + 1) - fvb_D X ⌊(m : ℝ) ^ 2 * u⌋₊) else 0)) := by
  unfold fvb_path
  rw [fvb_sum_formula _ (fvb_D_zero X) (by positivity)]

lemma fvb_toPath_apply {T : ℝ} {f : ℝ → ℝ × ℝ} (hf : Continuous f) (t : Icc (0 : ℝ) T) :
    fvb_toPath T f t = f t := by
  simp [fvb_toPath, hf]

lemma fvb_bdd_snd {T : ℝ} (f : fvb_Path T) : BddAbove (range fun u => (f u).2) :=
  (isCompact_range (continuous_snd.comp f.continuous)).bddAbove

theorem fvb_maxVP_path (X : Seq) {m J : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    (hJ : (J : ℝ) ≤ T * (m : ℝ) ^ 2) (b : ℝ) :
    fvb_maxVP (fvb_toPath T (fvb_path X m J)) ≤ b ↔ ∀ i ≤ J, (RW X .C i : ℝ) / m ≤ b := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hc := continuous_fvb_path X m J
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  unfold fvb_maxVP
  constructor
  · intro h i hi
    have hiT : (i : ℝ) / (m : ℝ) ^ 2 ∈ Icc (0 : ℝ) T := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm2]
      have : (i : ℝ) ≤ J := by exact_mod_cast hi
      linarith
    have hle := le_csSup (fvb_bdd_snd (fvb_toPath T (fvb_path X m J)))
      (mem_range_self (⟨_, hiT⟩ : Icc (0 : ℝ) T))
    refine le_trans (le_of_eq ?_) (hle.trans h)
    simp only [fvb_toPath_apply hc]
    rw [fvb_path_eq X m J hiT.1]
    have e : (m : ℝ) ^ 2 * ((i : ℝ) / (m : ℝ) ^ 2) = i := by field_simp
    rw [e, Nat.floor_natCast, min_eq_left hi]
    split_ifs
    · simp [fvb_clamp_of_le_zero, fvb_D, div_eq_inv_mul]
    · simp [fvb_D, div_eq_inv_mul]
  · intro h
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    simp only [fvb_toPath_apply hc]
    rw [fvb_path_eq X m J u.2.1]
    set n := ⌊(m : ℝ) ^ 2 * (u : ℝ)⌋₊
    split_ifs with hn
    · rw [min_eq_left hn.le]
      set c := fvb_clamp ((m : ℝ) ^ 2 * u - n)
      have hc0 := fvb_clamp_nonneg ((m : ℝ) ^ 2 * u - n)
      have hc1 := fvb_clamp_le_one ((m : ℝ) ^ 2 * u - n)
      have h1 := h n hn.le
      have h2 := h (n + 1) hn
      simp only [fvb_D, Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
      have e : (m : ℝ)⁻¹ * ((RW X .C n : ℝ) + c * ((RW X .C (n + 1) : ℝ) - RW X .C n)) =
          (1 - c) * ((RW X .C n : ℝ) / m) + c * ((RW X .C (n + 1) : ℝ) / m) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - c)
      have := mul_le_mul_of_nonneg_left h2 hc0
      nlinarith
    · rw [min_eq_right (by omega)]
      have := h J le_rfl
      simpa [fvb_D, div_eq_inv_mul] using this

theorem fvb_maxVP_lip {T : ℝ} (hT : 0 < T) : LipschitzWith 1 (fvb_maxVP (T := T)) := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  refine LipschitzWith.of_le_add fun f g => ?_
  unfold fvb_maxVP
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := f) (g := g) u
  have h2 : |(f u).2 - (g u).2| ≤ dist (f u) (g u) := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have h3 := le_csSup (fvb_bdd_snd g) (mem_range_self u)
  have := (abs_le.1 h2).2
  simp only at h3 ⊢
  linarith

/-- Brownian scaling of `ZB`. -/
lemma fvb_ZB_scale {Ω' : Type*} (B : Fin 4 → ℝ≥0 → Ω' → ℝ) (p : unitInterval) {a : ℝ}
    (ha : 0 < a) (ω : Ω') (s : ℝ) :
    ZB (fun i t ω => (√((a ^ 2).toNNReal : ℝ))⁻¹ * B i ((a ^ 2).toNNReal * t) ω) p ω s =
      a⁻¹ • ZB B p ω (a ^ 2 * s) := by
  have ha2 : (0 : ℝ) ≤ a ^ 2 := by positivity
  have hsq : √((a ^ 2).toNNReal : ℝ) = a := by
    rw [Real.coe_toNNReal _ ha2, Real.sqrt_sq ha.le]
  have hmul : ∀ y : ℝ, (a ^ 2).toNNReal * y.toNNReal = (a ^ 2 * y).toNNReal := fun y =>
    (Real.toNNReal_mul ha2).symm
  unfold ZB
  rw [← Lmap_smul]
  congr 1
  by_cases hs : 0 ≤ s
  · have hs' : 0 ≤ a ^ 2 * s := by positivity
    rw [if_pos hs, if_pos hs', show alpha p * (a ^ 2 * s) = a ^ 2 * (alpha p * s) by ring]
    simp only [hsq, hmul, Prod.smul_mk, smul_eq_mul]
  · have hs' : ¬ 0 ≤ a ^ 2 * s := by
      intro h; apply hs
      exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < a ^ 2)
    rw [if_neg hs, if_neg hs', show alpha p * -(a ^ 2 * s) = a ^ 2 * (alpha p * -s) by ring,
      show -(a ^ 2 * s) = a ^ 2 * -s by ring]
    simp only [hsq, hmul, Prod.smul_mk, smul_eq_mul]

theorem fvb_levelCross_a (hLC : Imported.LevelCross) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') [IsProbabilityMeasure P'] (B : Fin 4 → ℝ≥0 → Ω' → ℝ)
    (hB : ∀ i, IsBrownianReal (B i) P') (hind : iIndepFun (fun i ω => fun t => B i t ω) P')
    (p : unitInterval) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P', ∃ τ > 0, (fvb_w B p ω τ).1 = a ∧ (∀ s, 0 ≤ s → s < τ → (fvb_w B p ω s).1 < a) ∧
      ∀ ε > 0, ∃ s ∈ Ioo τ (τ + ε), a < (fvb_w B p ω s).1 := by
  set c : ℝ≥0 := (a ^ 2).toNNReal with hcdef
  have ha2 : (0 : ℝ) < a ^ 2 := by positivity
  have hc0 : c ≠ 0 := by
    intro h; rw [hcdef, Real.toNNReal_eq_zero] at h; linarith
  set B' : Fin 4 → ℝ≥0 → Ω' → ℝ := fun i t ω => (√(c : ℝ))⁻¹ * B i (c * t) ω with hB'def
  have hB' : ∀ i, IsBrownianReal (B' i) P' := fun i => (hB i).smul hc0
  have hind' : iIndepFun (fun i ω => fun t => B' i t ω) P' := by
    have := hind.comp (fun _ (f : ℝ≥0 → ℝ) => fun t => (√(c : ℝ))⁻¹ * f (c * t))
      (fun _ => by fun_prop)
    exact this
  have key : ∀ ω s, -crd .H (ZB B' p ω (-s)) = a⁻¹ * (fvb_w B p ω (a ^ 2 * s)).1 := by
    intro ω s
    rw [hB'def, hcdef, fvb_ZB_scale B p ha ω (-s)]
    simp only [fvb_w, crd, Prod.smul_fst, smul_eq_mul]
    rw [show a ^ 2 * -s = -(a ^ 2 * s) by ring]; ring
  filter_upwards [hLC P' B' hB' hind' p] with ω hω
  obtain ⟨τ, hτ0, hτ1, hτb, hτc⟩ := hω
  have ha' : a ≠ 0 := ha.ne'
  refine ⟨a ^ 2 * τ, by positivity, ?_, ?_, ?_⟩
  · rw [key] at hτ1
    field_simp at hτ1; linarith
  · intro s hs0 hs
    have h := hτb (s / a ^ 2) (by positivity) (by rw [div_lt_iff₀ ha2]; linarith)
    rw [key, show a ^ 2 * (s / a ^ 2) = s by field_simp] at h
    rwa [inv_mul_lt_iff₀ ha, mul_one] at h
  · intro ε hε
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hτc (ε / a ^ 2) (by positivity)
    refine ⟨a ^ 2 * s, ⟨by nlinarith, ?_⟩, ?_⟩
    · have := mul_lt_mul_of_pos_left hs2 ha2
      rw [mul_add, show a ^ 2 * (ε / a ^ 2) = ε by field_simp] at this
      exact this
    · rw [key, lt_inv_mul_iff₀ ha, mul_one] at hs
      exact hs

/-! ### Hitting times along a general scale -/

/-- Uniform approximation of `u(k/N_j)` by `a j k` on `k ≤ T N_j`. -/
def fvb_UA (a : ℕ → ℕ → ℝ) (N : ℕ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ T * N j → |a j k - u (k / N j)| < ε

theorem fvb_hitT_tendsto {u : ℝ → ℝ} (hu : Continuous u) {τ : ℝ} (hτ : 0 < τ)
    (hbelow : ∀ s, 0 ≤ s → s < τ → u s < 1)
    (hcross : ∀ ε > 0, ∃ s ∈ Ioo τ (τ + ε), 1 < u s)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {a : ℕ → ℕ → ℝ} (ha : fvb_UA a N u) :
    (∀ᶠ j : ℕ in atTop, ∃ k, 1 ≤ a j k) ∧
      Tendsto (fun j => (hitT (a j) : ℝ) / N j) atTop (𝓝 τ) := by
  have hNpos : ∀ᶠ j in atTop, 0 < N j := hN.eventually_gt_atTop 0
  have hup : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∃ k : ℕ, 1 ≤ a j k ∧ (k : ℝ) / N j < τ + ε := by
    intro ε hε
    obtain ⟨s, ⟨hs1, hs2⟩, hus⟩ := hcross ε hε
    set δ := (u s - 1) / 2 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    obtain ⟨η, hη, hηu⟩ := Metric.continuous_iff.1 hu s δ hδpos
    have hsmall : ∀ᶠ j : ℕ in atTop, 1 / N j < min η (τ + ε - s) := by
      have ht : Tendsto (fun j => 1 / N j) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hN
      exact ht.eventually (gt_mem_nhds (lt_min hη (by linarith)))
    filter_upwards [hsmall, ha (τ + ε) δ hδpos, hNpos] with m hm hmA hm2
    set k := ⌈s * N m⌉₊
    have hk1 : s * N m ≤ k := Nat.le_ceil _
    have hs0 : 0 < s := by linarith
    have hk2 : (k : ℝ) < s * N m + 1 := Nat.ceil_lt_add_one (by positivity)
    have hks1 : s ≤ (k : ℝ) / N m := by rw [le_div_iff₀ hm2]; exact hk1
    have hks2 : (k : ℝ) / N m < s + 1 / N m := by
      rw [div_lt_iff₀ hm2, add_mul, one_div, inv_mul_cancel₀ hm2.ne']; exact hk2
    have hdist : dist ((k : ℝ) / N m) s < η := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left η (τ + ε - s)]
    have hu1 : 1 + δ < u ((k : ℝ) / N m) := by
      have := hηu _ hdist
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).1
      rw [hδ] at this ⊢; linarith
    have hkT : (k : ℝ) ≤ (τ + ε) * N m := by
      have : (k : ℝ) / N m < τ + ε := by
        linarith [min_le_right η (τ + ε - s)]
      rw [div_lt_iff₀ hm2] at this; linarith
    have := hmA k hkT
    refine ⟨k, ?_, by linarith [min_le_right η (τ + ε - s)]⟩
    have := (abs_lt.1 this).1
    linarith
  have hex : ∀ᶠ j : ℕ in atTop, ∃ k, 1 ≤ a j k := by
    filter_upwards [hup 1 one_pos] with m hm
    obtain ⟨k, hk, -⟩ := hm
    exact ⟨k, hk⟩
  refine ⟨hex, ?_⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · filter_upwards [hNpos] with m hm2
      exact lt_of_lt_of_le hb0 (div_nonneg (Nat.cast_nonneg _) hm2.le)
    obtain ⟨x, hx, hxmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_isMaxOn
      (nonempty_Icc.2 hb0) hu.continuousOn
    have hM : u x < 1 := hbelow x hx.1 (lt_of_le_of_lt hx.2 hb)
    set δ := 1 - u x
    have hδ : 0 < δ := by simp only [δ]; linarith
    filter_upwards [hex, ha b δ hδ, hNpos] with m hm hmA hm2
    have h1 := (hitT_spec hm).1
    rw [lt_div_iff₀ hm2]
    by_contra hc
    push Not at hc
    have := hmA _ (by linarith)
    have hmem : (hitT (a m) : ℝ) / N m ∈ Icc 0 b :=
      ⟨div_nonneg (Nat.cast_nonneg _) hm2.le, by rw [div_le_iff₀ hm2]; linarith⟩
    have hmx : u ((hitT (a m) : ℝ) / N m) ≤ u x := hxmax hmem
    have := (abs_lt.1 ‹|a m (hitT (a m)) - u _| < δ›).2
    simp only [δ] at *
    linarith
  · filter_upwards [hup (b - τ) (by linarith), hNpos] with m hmk hm2
    obtain ⟨k, hk1, hk2⟩ := hmk
    have hle : hitT (a m) ≤ k := by
      by_contra hc
      push Not at hc
      exact absurd hk1 (not_le.2 ((hitT_spec ⟨k, hk1⟩).2 k hc))
    calc (hitT (a m) : ℝ) / N m ≤ (k : ℝ) / N m := by
          gcongr
      _ < b := by linarith

theorem fvb_val_at_hitT {v : ℝ → ℝ} (hv : Continuous v) {τ : ℝ} {N : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) {b : ℕ → ℕ → ℝ}
    (hb : fvb_UA b N v) {J : ℕ → ℕ}
    (hJ : Tendsto (fun j => (J j : ℝ) / N j) atTop (𝓝 τ)) :
    Tendsto (fun j => b j (J j)) atTop (𝓝 (v τ)) := by
  have hvJ : Tendsto (fun j => v ((J j : ℝ) / N j)) atTop (𝓝 (v τ)) :=
    (hv.tendsto τ).comp hJ
  rw [Metric.tendsto_atTop] at hvJ ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hvJ (ε / 2) (by linarith)
  have hJb : ∀ᶠ j in atTop, (J j : ℝ) / N j < τ + 1 :=
    hJ.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((hJb.and (hb (τ + 1) (ε / 2) (by linarith))).and (hN.eventually_gt_atTop 0))
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  obtain ⟨⟨h1, h2⟩, hm2⟩ := hN₂ m (le_of_max_le_right hm)
  have h3 := h2 (J m) (by rw [div_lt_iff₀ hm2] at h1; linarith)
  have h4 := hN₁ m (le_of_max_le_left hm)
  rw [Real.dist_eq] at h4 ⊢
  calc |b m (J m) - v τ| ≤ |b m (J m) - v ((J m : ℝ) / N m)| +
        |v ((J m : ℝ) / N m) - v τ| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h3 h4
    _ = ε := by ring

/-! ### Path convergence (deterministic) -/

lemma fvb_norm_step (X : Seq) (n : ℕ) : ‖fvb_D X (n + 1) - fvb_D X n‖ ≤ 1 := by
  have h1 : |((RW X .H (n + 1) : ℤ) : ℝ) - RW X .H n| ≤ 1 := by exact_mod_cast RW_step X .H n
  have h2 : |((RW X .C (n + 1) : ℤ) : ℝ) - RW X .C n| ≤ 1 := by exact_mod_cast RW_step X .C n
  simp only [fvb_D, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
  exact max_le h1 h2

lemma fvb_path_near (X : Seq) {m : ℕ} (J : ℕ) (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    dist (fvb_path X m J u) (((m : ℝ)⁻¹) • fvb_D X (min ⌊(m : ℝ) ^ 2 * u⌋₊ J)) ≤ (m : ℝ)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [fvb_path_eq X m J hu, dist_eq_norm, ← smul_sub, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hm0.le)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm0.le)) (le_of_eq (mul_one _))
  split_ifs
  · rw [norm_smul, Real.norm_of_nonneg (fvb_clamp_nonneg _)]
    exact le_trans (mul_le_mul (fvb_clamp_le_one _) (fvb_norm_step X _) (norm_nonneg _)
      zero_le_one) (le_of_eq (mul_one 1))
  · simp

lemma fvb_path_conv {X : ℕ → Seq} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {J : ℕ → ℕ}
    {w : ℝ → ℝ × ℝ} (hw : Continuous w) {τ : ℝ} (hτ : 0 ≤ τ)
    (hJ : Tendsto (fun j => (J j : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 τ))
    (hH : fvb_UA (fun j k => aRW (X j) .H (M j) k) (fun j => (M j : ℝ) ^ 2) (fun t => (w t).1))
    (hC : fvb_UA (fun j k => aRW (X j) .C (M j) k) (fun j => (M j : ℝ) ^ 2) (fun t => (w t).2))
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun j => fvb_toPath T (fvb_path (X j) (M j) (J j))) atTop
      (𝓝 (fvb_toPath T (fun u => w (min u τ)))) := by
  have hwc : Continuous (fun u => w (min u τ)) := hw.comp (continuous_id.min continuous_const)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L := T + τ + 2 with hL
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).uniformContinuousOn_of_continuous hw.continuousOn)
    (ε / 4) (by linarith)
  have hMr : Tendsto (fun j => (M j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hM2 : Tendsto (fun j => (M j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hMr
  have h1 : ∀ᶠ j in atTop, (M j : ℝ)⁻¹ < ε / 4 :=
    (tendsto_inv_atTop_zero.comp hMr).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ j in atTop, ((M j : ℝ) ^ 2)⁻¹ < δ / 2 :=
    (tendsto_inv_atTop_zero.comp hM2).eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ j in atTop, |(J j : ℝ) / (M j : ℝ) ^ 2 - τ| < min (δ / 2) 1 := by
    filter_upwards [(Metric.tendsto_nhds.1 hJ) (min (δ / 2) 1) (lt_min (by linarith) one_pos)] with j hj
    rwa [Real.dist_eq] at hj
  filter_upwards [h1, h2, h3, hH L (ε / 4) (by linarith), hC L (ε / 4) (by linarith),
    hM.eventually_ge_atTop 1] with j hj1 hj2 hj3 hjH hjC hjM
  have hm0 : (0 : ℝ) < M j := by exact_mod_cast hjM
  have hm2 : (0 : ℝ) < (M j : ℝ) ^ 2 := by positivity
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by linarith : (0 : ℝ) ≤ 3 * (ε / 4))).2
    fun u => ?_) (by linarith)
  rw [fvb_toPath_apply (continuous_fvb_path _ _ _), fvb_toPath_apply hwc]
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have huT : (u : ℝ) ≤ T := u.2.2
  have hd1 := fvb_path_near (X j) (J j) hjM hu0
  set x := (M j : ℝ) ^ 2 * (u : ℝ) with hx
  set i := min ⌊x⌋₊ (J j) with hi
  have hj3' := abs_lt.1 (lt_of_lt_of_le hj3 (min_le_right _ _))
  have hj3'' := abs_lt.1 (lt_of_lt_of_le hj3 (min_le_left _ _))
  have hJle : (J j : ℝ) / (M j) ^ 2 < τ + 1 := by linarith
  have hiJ : (i : ℝ) ≤ J j := by exact_mod_cast min_le_right _ _
  have hiL : (i : ℝ) ≤ L * (M j) ^ 2 := by
    have : (J j : ℝ) ≤ (τ + 1) * (M j) ^ 2 := by rw [div_lt_iff₀ hm2] at hJle; linarith
    have : (τ + 1) * (M j : ℝ) ^ 2 ≤ L * (M j) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hm2.le
    linarith
  have hd2 : dist (((M j : ℝ)⁻¹) • fvb_D (X j) i) (w (i / (M j) ^ 2)) < ε / 4 := by
    have eH := hjH i hiL
    have eC := hjC i hiL
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]; simpa [fvb_D, aRW, div_eq_inv_mul] using eH
    · rw [Real.dist_eq]; simpa [fvb_D, aRW, div_eq_inv_mul] using eC
  have hiM : (i : ℝ) / (M j) ^ 2 ≤ (J j : ℝ) / (M j) ^ 2 :=
    div_le_div_of_nonneg_right hiJ hm2.le
  have hd3 : dist (w (i / (M j) ^ 2)) (w (min (u : ℝ) τ)) < ε / 4 := by
    refine hδw _ ⟨by positivity, by linarith⟩ _ ⟨le_min hu0 hτ, by
      linarith [min_le_right (u : ℝ) τ]⟩ ?_
    rw [Real.dist_eq]
    have e : (i : ℝ) / (M j) ^ 2 = min ((⌊x⌋₊ : ℝ) / (M j) ^ 2) ((J j : ℝ) / (M j) ^ 2) := by
      rw [hi, Nat.cast_min, min_div_div_right hm2.le]
    rw [e]
    refine lt_of_le_of_lt (abs_min_sub_min_le_max _ _ _ _) (max_lt ?_ (by linarith [abs_lt.2 hj3'']))
    have f1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by positivity)
    have f2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have e2 : (⌊x⌋₊ : ℝ) / (M j) ^ 2 - u = ((⌊x⌋₊ : ℝ) - x) / (M j) ^ 2 := by
      rw [hx]; field_simp
    rw [e2, abs_div, abs_of_pos hm2, div_lt_iff₀ hm2]
    have hb : 1 < δ / 2 * (M j) ^ 2 := by
      have := mul_lt_mul_of_pos_right hj2 hm2
      rwa [inv_mul_cancel₀ hm2.ne'] at this
    rw [abs_lt]; constructor <;> linarith
  calc dist (fvb_path (X j) (M j) (J j) u) (w (min (u : ℝ) τ))
      ≤ dist (fvb_path (X j) (M j) (J j) u) (((M j : ℝ)⁻¹) • fvb_D (X j) i) +
        dist (((M j : ℝ)⁻¹) • fvb_D (X j) i) (w (i / (M j) ^ 2)) +
        dist (w (i / (M j) ^ 2)) (w (min (u : ℝ) τ)) := dist_triangle4 _ _ _ _
    _ ≤ 3 * (ε / 4) := by linarith

/-- Rescaling the level: `RW/R_j ≈ u/a` when `R_j/M_j → a`. -/
lemma fvb_UA_level {X : ℕ → Seq} {M R : ℕ → ℕ} (hM : Tendsto M atTop atTop) {a : ℝ} (ha0 : 0 < a)
    (hR : Tendsto (fun j => (R j : ℝ) / M j) atTop (𝓝 a)) {u : ℝ → ℝ} (hu : Continuous u)
    (hH : fvb_UA (fun j k => aRW (X j) .H (M j) k) (fun j => (M j : ℝ) ^ 2) u) :
    fvb_UA (fun j k => aRW (X j) .H (R j) k) (fun j => (M j : ℝ) ^ 2) (fun t => u t / a) := by
  intro T' ε hε
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |T'|)).exists_bound_of_continuousOn
    hu.continuousOn
  set ρm := a⁻¹ + 1 with hρm
  have hρm0 : 0 < ρm := by positivity
  set ε₁ := ε / (4 * ρm) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set η := ε / (2 * (|K| + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hρ : Tendsto (fun j => (M j : ℝ) / R j) atTop (𝓝 a⁻¹) := by
    refine (hR.inv₀ ha0.ne').congr fun j => ?_
    simp [inv_div]
  have hR1 : ∀ᶠ j in atTop, 1 ≤ R j := by
    filter_upwards [hR.eventually (lt_mem_nhds ha0)] with j hj
    by_contra h; push Not at h
    have : R j = 0 := by omega
    simp [this] at hj
  filter_upwards [(Metric.tendsto_nhds.1 hρ) (min η 1) (lt_min hη0 one_pos), hH T' ε₁ hε₁0,
    hM.eventually_ge_atTop 1, hR1] with j hj1 hj3 hjM hjR k hk
  have hm0 : (0 : ℝ) < M j := by exact_mod_cast hjM
  have hr0 : (0 : ℝ) < R j := by exact_mod_cast hjR
  have hm2 : (0 : ℝ) < (M j : ℝ) ^ 2 := by positivity
  have e : aRW (X j) .H (R j) k = ((M j : ℝ) / R j) * aRW (X j) .H (M j) k := by
    simp only [aRW]; field_simp
  rw [e]
  set ρ := (M j : ℝ) / R j
  set x := aRW (X j) .H (M j) k
  set y := u ((k : ℝ) / (M j : ℝ) ^ 2)
  have hxy : |x - y| < ε₁ := hj3 k hk
  have hy : |y| ≤ |K| := by
    have hmem : (k : ℝ) / (M j : ℝ) ^ 2 ∈ Icc (0 : ℝ) |T'| := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm2]; linarith [le_abs_self T', mul_le_mul_of_nonneg_right
        (le_abs_self T') hm2.le]
    have := hK _ hmem
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self K)
  rw [Real.dist_eq] at hj1
  have hρ1 : |ρ - a⁻¹| < η := lt_of_lt_of_le hj1 (min_le_left _ _)
  have hρ2 : |ρ| ≤ ρm := by
    have := abs_lt.1 (lt_of_lt_of_le hj1 (min_le_right _ _))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ)]; linarith
  have b1 : |ρ| * |x - y| ≤ ρm * ε₁ := mul_le_mul hρ2 hxy.le (abs_nonneg _) hρm0.le
  have b2 : |ρ - a⁻¹| * |y| ≤ η * (|K| + 1) :=
    mul_le_mul hρ1.le (by linarith) (abs_nonneg _) hη0.le
  have e1 : ρm * ε₁ = ε / 4 := by rw [hε₁]; field_simp
  have e2 : η * (|K| + 1) = ε / 2 := by rw [hη]; field_simp
  calc |ρ * x - y / a| = |ρ * (x - y) + (ρ - a⁻¹) * y| := by congr 1; field_simp; ring
    _ ≤ |ρ * (x - y)| + |(ρ - a⁻¹) * y| := abs_add_le _ _
    _ = |ρ| * |x - y| + |ρ - a⁻¹| * |y| := by rw [abs_mul, abs_mul]
    _ < ε := by linarith

theorem fvb_prefix_conv (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (T : ℝ) (hT : 0 < T) {M R : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (hR : Tendsto (fun j => (R j : ℝ) / M j) atTop (𝓝 a)) :
    ∀ᵐ ω ∂C.P,
      Tendsto (fun j => fvb_toPath T (fvb_path (C.Xs (M j ^ 2) ω) (M j) (JH (C.Xs (M j ^ 2) ω) (R j))))
        atTop (𝓝 (fvb_toPath T (fvb_stop a (fvb_w C.B p ω)))) ∧
      Tendsto (fun j => (JH (C.Xs (M j ^ 2) ω) (R j) : ℝ) / (M j : ℝ) ^ 2) atTop
        (𝓝 (fvb_tau a (fvb_w C.B p ω))) ∧
      Tendsto (fun j => (LH (C.Xs (M j ^ 2) ω) (R j) : ℝ) / M j) atTop
        (𝓝 ((fvb_w C.B p ω (fvb_tau a (fvb_w C.B p ω))).2)) ∧
      0 < fvb_tau a (fvb_w C.B p ω) ∧
      ∀ᶠ j in atTop, 1 ≤ JH (C.Xs (M j ^ 2) ω) (R j) := by
  have hnf : ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.hXm n).aemeasurable (by rw [C.hlaw n]; exact ae_noflex p)
  filter_upwards [C.hconv, ae_continuous_ZB C.B C.hB p, hnf,
    fvb_levelCross_a hLC C.P C.B C.hB C.hind p ha0] with ω hconv hZ hX hτ
  obtain ⟨τ, hτ0, hτ1, hτb, hτc⟩ := hτ
  set w := fvb_w C.B p ω with hwdef
  have hw : Continuous w := by
    have h1 : Continuous fun t => ZB C.B p ω (-t) := hZ.comp continuous_neg
    exact ((continuous_fst.comp h1).neg).prodMk ((continuous_snd.comp h1).neg)
  have htau : fvb_tau a w = τ := by
    refine IsLeast.csInf_eq ⟨⟨hτ0.le, hτ1.ge⟩, fun s hs => ?_⟩
    by_contra hc; push Not at hc
    exact absurd hs.2 (not_le.2 (hτb s hs.1 hc))
  have hUH := unifApprox_RW hX hZ hconv .H
  have hUC := unifApprox_RW hX hZ hconv .C
  set X : ℕ → Seq := fun j => C.Xs (M j ^ 2) ω with hXdef
  have hH : fvb_UA (fun j k => aRW (X j) .H (M j) k) (fun j => (M j : ℝ) ^ 2)
      (fun t => (w t).1) := fun T' ε hε => hM.eventually (hUH T' ε hε)
  have hC : fvb_UA (fun j k => aRW (X j) .C (M j) k) (fun j => (M j : ℝ) ^ 2)
      (fun t => (w t).2) := fun T' ε hε => hM.eventually (hUC T' ε hε)
  have hM2 : Tendsto (fun j => (M j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hM)
  have hRa := fvb_UA_level hM ha0 hR (continuous_fst.comp hw) hH
  have hu' : Continuous fun t => (w t).1 / a := (continuous_fst.comp hw).div_const a
  obtain ⟨hex, hJ⟩ := fvb_hitT_tendsto hu' hτ0
    (fun s h1 h2 => by rw [div_lt_one ha0]; exact hτb s h1 h2)
    (fun ε hε => by
      obtain ⟨s, hs, h⟩ := hτc ε hε
      exact ⟨s, hs, by rw [one_lt_div ha0]; exact h⟩) hM2 hRa
  have hR1 : ∀ᶠ j in atTop, 1 ≤ R j := by
    filter_upwards [hR.eventually (lt_mem_nhds ha0)] with j hj
    by_contra h; push Not at h
    have : R j = 0 := by omega
    simp [this] at hj
  have hev : ∀ᶠ j in atTop, JH (X j) (R j) = hitT (aRW (X j) .H (R j)) ∧ 1 ≤ JH (X j) (R j) := by
    filter_upwards [hex, hR1] with j hj hj1
    exact JH_eq_hitT (hX _) hj1 hj
  have hJ' : Tendsto (fun j => (JH (X j) (R j) : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 τ) :=
    hJ.congr' (by filter_upwards [hev] with j hj; rw [hj.1])
  have hL := fvb_val_at_hitT (continuous_snd.comp hw) hM2 hC hJ'
  have hL' : Tendsto (fun j => (LH (X j) (R j) : ℝ) / M j) atTop (𝓝 ((w τ).2)) := by
    refine hL.congr' ?_
    filter_upwards [hev, hR1] with j hj hj1
    rw [LH_eq_RW (hX _) hj1 (exists_NH_of_JH hj.2)]
    rfl
  have hP := fvb_path_conv hM hw hτ0.le hJ' hH hC hT
  have hstop : fvb_stop a w = fun u => w (min u τ) := by
    funext u; simp only [fvb_stop, htau]
  rw [hstop, htau]
  exact ⟨hP, hJ', hL', hτ0, hev.mono fun j hj => hj.2⟩

/-! ### Tightness of `max |D| / d` -/

lemma fvb_meas_RW (b : Burger) (i : ℕ) : Measurable fun X => (RW X b i : ℝ) := by
  have h1 := Sheffield.Proved.BM.measurable_walk_Y (fun s => val b s) (-1)
  have h2 := Sheffield.Proved.BM.measurable_walk_Y (fun s => val b s) (-1 - (i : ℤ))
  have : (fun X => (RW X b i : ℝ)) = fun X =>
      ((dB X b (-1) : ℤ) : ℝ) - ((dB X b (-1 - (i : ℤ)) : ℤ) : ℝ) := by
    funext X; simp [RW]
  rw [this]
  exact h1.sub h2

lemma fvb_meas_D (i : ℕ) : Measurable fun X => fvb_D X i :=
  (fvb_meas_RW .H i).prodMk (fvb_meas_RW .C i)

lemma fvb_meas_maxD_JH (d : ℕ) : Measurable fun X => fvb_maxD X (JH X d) :=
  fvb_measurable_maxD d

lemma fvb_RW_bound {X : Seq} {b : Burger} {d i : ℕ} (hd : 1 ≤ d) {c K : ℝ}
    (e : |aRW X b d i - -c| < 1) (hc : |c| ≤ K) : |(RW X b i : ℝ)| ≤ (K + 1) * d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [aRW] at e
  have h1 := abs_sub_abs_le_abs_sub ((RW X b i : ℝ) / d) (-c)
  rw [abs_neg] at h1
  have h2 : |(RW X b i : ℝ) / d| ≤ K + 1 := by linarith
  rwa [abs_div, abs_of_pos hd0, div_le_iff₀ hd0] at h2

lemma fvb_ae_bdd (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ᵐ ω ∂C.P, ∃ n : ℕ, ∀ᶠ d : ℕ in atTop,
      fvb_maxD (C.Xs (d ^ 2) ω) (JH (C.Xs (d ^ 2) ω) d) ≤ n * d := by
  have hnf : ∀ᵐ ω ∂C.P, ∀ n k, Y (C.Xs n ω) k ≠ .flex := ae_all_iff.2 fun n =>
    ae_of_ae_map (C.hXm n).aemeasurable (by rw [C.hlaw n]; exact ae_noflex p)
  filter_upwards [C.hconv, ae_continuous_ZB C.B C.hB p, hnf, JH_law_ae hLC C]
    with ω hconv hZ hX hJL
  set τ := tauU C.B p ω
  have hJ : Tendsto (fun m : ℕ => (JH (C.Xs (m ^ 2) ω) m : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 τ) :=
    (continuous_fst.tendsto _).comp hJL
  have hW : Continuous fun t => ZB C.B p ω (-t) := hZ.comp continuous_neg
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ + 1)).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨⌈K⌉₊ + 1, ?_⟩
  filter_upwards [hJ.eventually (gt_mem_nhds (lt_add_one τ)),
    unifApprox_RW hX hZ hconv .H (τ + 1) 1 one_pos, unifApprox_RW hX hZ hconv .C (τ + 1) 1 one_pos,
    eventually_ge_atTop 1] with d hd1 hdH hdC hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hKn : (K + 1) * d ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) * d := by
    refine mul_le_mul_of_nonneg_right ?_ hd0.le
    push_cast; linarith [Nat.le_ceil K]
  unfold fvb_maxD
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hi' : i ≤ JH (C.Xs (d ^ 2) ω) d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hiT : (i : ℝ) ≤ (τ + 1) * (d : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hd2] at hd1
    have : (i : ℝ) ≤ JH (C.Xs (d ^ 2) ω) d := by exact_mod_cast hi'
    linarith
  have hmem : (i : ℝ) / (d : ℝ) ^ 2 ∈ Icc (0 : ℝ) (τ + 1) :=
    ⟨by positivity, by rw [div_le_iff₀ hd2]; exact hiT⟩
  have hb := hK _ hmem
  have bH := fvb_RW_bound hd (hdH i hiT) ((norm_fst_le _).trans hb)
  have bC := fvb_RW_bound hd (hdC i hiT) ((norm_snd_le _).trans hb)
  simp only [fvb_D, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (bH.trans hKn) (bC.trans hKn)

theorem fvb_tight (hLC : Imported.LevelCross) {p : unitInterval} (C : Coupling p) :
    ∀ θ > 0, ∃ x : ℝ, 0 < x ∧ ∀ᶠ d : ℕ in atTop,
      (mu p {X | x * d < fvb_maxD X (JH X d)}).toReal < θ := by
  intro θ hθ
  set f : ℕ → C.Ω → ℝ := fun d ω => fvb_maxD (C.Xs (d ^ 2) ω) (JH (C.Xs (d ^ 2) ω) d) with hf
  have hfm : ∀ d, Measurable (f d) := fun d => (fvb_meas_maxD_JH d).comp (C.hXm _)
  set H : ℕ → Set C.Ω := fun N => ⋃ d, ⋃ (_ : N ≤ d), {ω | (N : ℝ) * d < f d ω} with hH
  have hHm : ∀ N, MeasurableSet (H N) := fun N =>
    MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (hfm d)
  have hanti : Antitone H := by
    intro N N' hNN' ω hω
    simp only [hH, mem_iUnion, mem_setOf_eq] at hω ⊢
    obtain ⟨d, hd, h⟩ := hω
    refine ⟨d, hNN'.trans hd, lt_of_le_of_lt ?_ h⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNN') (Nat.cast_nonneg _)
  have hnull : C.P (⋂ N, H N) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (fvb_ae_bdd hLC C))
    intro ω hω hex
    obtain ⟨n, hn⟩ := hex
    obtain ⟨D, hD⟩ := eventually_atTop.1 hn
    have := mem_iInter.1 hω (max n D)
    simp only [hH, mem_iUnion, mem_setOf_eq] at this
    obtain ⟨d, hd, h⟩ := this
    have h1 := hD d (le_trans (le_max_right _ _) hd)
    have h2 : (n : ℝ) * d ≤ ((max n D : ℕ) : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left n D) (Nat.cast_nonneg _)
    simp only [hf] at h
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := C.P) (fun N => (hHm N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hθ)))
  set N := max N₀ 1
  refine ⟨N, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with d hd
  have hS : MeasurableSet {X | (N : ℝ) * d < fvb_maxD X (JH X d)} :=
    measurableSet_lt measurable_const (fvb_meas_maxD_JH d)
  rw [← C.hlaw (d ^ 2), Measure.map_apply (C.hXm _) hS]
  refine ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt (measure_mono ?_) (hN₀ N (le_max_left _ _)))
  intro ω hω
  simp only [hH, mem_iUnion, mem_setOf_eq, mem_preimage] at hω ⊢
  exact ⟨d, hd, hω⟩

end FV



set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

section Ehelpers
variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

lemma fvb_cl_cl {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : fvb_cl s (fvb_cl s u) = fvb_cl s u := by
  unfold fvb_cl
  rw [min_eq_left (max_le hs (min_le_right _ _)), max_eq_right (le_max_left _ _)]

lemma fvb_Q_cl (p : unitInterval) (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) {s : ℝ} (hs : 0 ≤ s) (v : ℝ)
    (ω : Ω₂) (u : ℝ) : fvb_Q p W s v ω (fvb_cl s u) = fvb_Q p W s v ω u := by
  simp only [fvb_Q, fvb_R, fvb_br, fvb_cl_cl hs]

lemma fvb_cl_of_le {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) : fvb_cl s u = s := by
  unfold fvb_cl; rw [min_eq_right hu, max_eq_right hs]

lemma fvb_cl_mem {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : fvb_cl s u ∈ Icc 0 s :=
  ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩

lemma fvb_cl_of_mem {s u : ℝ} (hu : u ∈ Icc 0 s) : fvb_cl s u = u := by
  unfold fvb_cl; rw [min_eq_left hu.2, max_eq_right hu.1]

/-- Pathwise good event: all four Brownian paths are continuous. -/
def fvb_good (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (ω : Ω₂) : Prop := ∀ i, Continuous fun t => W i t ω

lemma fvb_ae_good (hW : ∀ i, IsBrownianReal (W i) P₂) : ∀ᵐ ω ∂P₂, fvb_good W ω :=
  ae_all_iff.2 fun i => (hW i).cont

lemma fvb_Q_cont_gen {X : Type*} [TopologicalSpace X] (p : unitInterval) {ω : Ω₂}
    (hω : fvb_good W ω) {g h k : X → ℝ} (hg : Continuous g) (hg0 : ∀ x, g x ≠ 0)
    (hh : Continuous h) (hk : Continuous k) :
    Continuous fun x => fvb_Q p W (g x) (h x) ω (k x) := by
  have cw : ∀ i, Continuous fun x : ℝ => W i x.toNNReal ω := fun i =>
    (hω i).comp continuous_real_toNNReal
  have hcl : Continuous fun x => fvb_cl (g x) (k x) := by unfold fvb_cl; fun_prop
  have hq : Continuous fun x => fvb_cl (g x) (k x) / g x := hcl.div hg hg0
  have hbr : ∀ i, Continuous fun x => fvb_br (W i) (g x) ω (k x) := fun i => by
    unfold fvb_br
    exact ((cw i).comp hcl).sub (hq.mul ((cw i).comp hg))
  have hR : Continuous fun x => fvb_R p W (g x) ω (k x) := by
    unfold fvb_R
    exact ((((continuous_const.sub hq).add (continuous_const.mul (hbr 0))).pow 2).add
      ((continuous_const.mul (hbr 1)).pow 2) |>.add ((continuous_const.mul (hbr 2)).pow 2)).sqrt
  unfold fvb_Q
  exact (continuous_const.sub hR).prodMk ((continuous_const.mul (continuous_const.sub hR)).add
    (((hh.sub continuous_const).mul hq).add (continuous_const.mul (hbr 3))))

lemma fvb_Q_cont (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : s ≠ 0) (v : ℝ) :
    Continuous (fvb_Q p W s v ω) :=
  fvb_Q_cont_gen (W := W) p hω continuous_const (fun _ => hs) continuous_const continuous_id


lemma fvb_aemeas_toPath (P₂ : Measure Ω₂) (T : ℝ) (f : Ω₂ → ℝ → ℝ × ℝ)
    (hc : ∀ᵐ ω ∂P₂, Continuous (f ω)) (he : ∀ t, AEMeasurable (fun ω => f ω t) P₂) :
    AEMeasurable (fun ω => fvb_toPath T (f ω)) P₂ := by
  have hN : NullMeasurable (fun ω => fvb_toPath T (f ω)) P₂ := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω₂ P₂)
      (g := fun ω => fvb_toPath T (f ω))).2 fun t => ?_
    exact ((he t).nullMeasurable.congr
      (hc.mono fun ω h => (fvb_toPath_apply h t).symm) :)
  exact hN.aemeasurable

lemma fvb_aemeas_Q_eval (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) (s v t : ℝ) :
    AEMeasurable (fun ω => fvb_Q p W s v ω t) P₂ := by
  have hm : ∀ i x, AEMeasurable (W i x) P₂ := fun i x => (hW i).aemeasurable x
  unfold fvb_Q fvb_R fvb_br
  fun_prop

lemma fvb_aemeas_Q (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) (T : ℝ) {s : ℝ}
    (hs : s ≠ 0) (v : ℝ) : AEMeasurable (fun ω => fvb_toPath T (fvb_Q p W s v ω)) P₂ :=
  fvb_aemeas_toPath P₂ T _ ((fvb_ae_good hW).mono fun ω hω => fvb_Q_cont p hω hs v)
    (fun t => fvb_aemeas_Q_eval hW p s v t)

lemma fvb_Q_contAt (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) (T : ℝ) {s : ℝ} (hs : 0 < s)
    (v : ℝ) : ContinuousAt (fun z : ℝ × ℝ => fvb_toPath T (fvb_Q p W z.1 z.2 ω)) (s, v) := by
  let Φ : C((ℝ × ℝ) × Icc (0:ℝ) T, ℝ × ℝ) :=
    ⟨fun x => fvb_Q p W (max x.1.1 (s / 2)) x.1.2 ω x.2,
      fvb_Q_cont_gen (W := W) p hω (by fun_prop)
        (fun x => (lt_max_of_lt_right (half_pos hs)).ne') (by fun_prop) (by fun_prop)⟩
  have hev : ∀ᶠ z in 𝓝 (s, v), Φ.curry z = fvb_toPath T (fvb_Q p W z.1 z.2 ω) := by
    have : ∀ᶠ z : ℝ × ℝ in 𝓝 (s, v), s / 2 < z.1 :=
      (continuous_fst.tendsto (s, v)).eventually (lt_mem_nhds (by linarith))
    filter_upwards [this] with z hz
    refine ContinuousMap.ext fun t => ?_
    rw [fvb_toPath_apply (fvb_Q_cont p hω (by linarith : (0:ℝ) < z.1).ne' z.2)]
    simp [Φ, max_eq_left hz.le]
  exact Φ.curry.continuous.continuousAt.congr hev

lemma fvb_maxVP_le {T : ℝ} (hT : 0 ≤ T) (f g : fvb_Path T) :
    fvb_maxVP f ≤ fvb_maxVP g + dist f g := by
  haveI : Nonempty (Icc (0:ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  have hbdd : ∀ h : fvb_Path T, BddAbove (range fun u => (h u).2) := fun h =>
    (isCompact_range (continuous_snd.comp h.continuous)).bddAbove
  unfold fvb_maxVP
  refine ciSup_le fun u => ?_
  have h1 : (f u).2 - (g u).2 ≤ dist f g := by
    calc (f u).2 - (g u).2 ≤ |(f u).2 - (g u).2| := le_abs_self _
      _ = dist (f u).2 (g u).2 := (Real.dist_eq _ _).symm
      _ ≤ dist (f u) (g u) := by rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ dist f g := ContinuousMap.dist_apply_le_dist u
  have h2 : (g u).2 ≤ sSup (range fun u => (g u).2) := le_ciSup (hbdd g) u
  linarith

lemma fvb_maxVP_cont {T : ℝ} (hT : 0 ≤ T) : Continuous (fvb_maxVP (T := T)) :=
  (LipschitzWith.of_le_add (fvb_maxVP_le hT)).continuous

lemma fvb_maxVP_Q_path (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {T s : ℝ} (v : ℝ)
    (hs : 0 < s) (hsT : s ≤ T) :
    fvb_maxVP (fvb_toPath T (fvb_Q p W s v ω)) = fvb_maxV s (fvb_Q p W s v ω) := by
  have hc := fvb_Q_cont p hω hs.ne' v
  unfold fvb_maxVP fvb_maxV
  congr 1
  ext y
  simp only [mem_range, mem_image]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fvb_cl s u, fvb_cl_mem hs.le u, ?_⟩
    rw [fvb_toPath_apply hc, fvb_Q_cl p W hs.le]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, hu.2.trans hsT⟩, by rw [fvb_toPath_apply hc]⟩


/-! ### Hitting times on path space -/

/-- Paths reaching level `a` in the first coordinate by time `x`. -/
def fvb_E (T₁ a x : ℝ) : Set (fvb_Path T₁) :=
  {f | ∃ u : Icc (0:ℝ) T₁, (u : ℝ) ≤ x ∧ a ≤ (f u).1}

lemma fvb_isClosed_E (T₁ a x : ℝ) : IsClosed (fvb_E T₁ a x) := by
  haveI : CompactSpace (Icc (0:ℝ) T₁) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h1 : Continuous fun q : fvb_Path T₁ × Icc (0:ℝ) T₁ => (q.2 : ℝ) := by fun_prop
  have h2 : Continuous fun q : fvb_Path T₁ × Icc (0:ℝ) T₁ => (q.1 q.2).1 :=
    continuous_fst.comp continuous_eval
  have hS : IsClosed {q : fvb_Path T₁ × Icc (0:ℝ) T₁ | (q.2 : ℝ) ≤ x ∧ a ≤ (q.1 q.2).1} :=
    (isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2)
  have : fvb_E T₁ a x =
      Prod.fst '' {q : fvb_Path T₁ × Icc (0:ℝ) T₁ | (q.2 : ℝ) ≤ x ∧ a ≤ (q.1 q.2).1} := by
    ext f
    constructor
    · rintro ⟨u, hu, ha⟩; exact ⟨(f, u), ⟨hu, ha⟩, rfl⟩
    · rintro ⟨⟨g, u⟩, ⟨hu, ha⟩, rfl⟩; exact ⟨u, hu, ha⟩
  rw [this]; exact isClosedMap_fst_of_compactSpace _ hS

/-- Path-space version of the hitting time. -/
def fvb_tauP (a T₁ : ℝ) (hT : 0 ≤ T₁) (f : fvb_Path T₁) : ℝ :=
  sInf {u | 0 ≤ u ∧ a ≤ (f (projIcc 0 T₁ hT u)).1}

lemma fvb_tauP_le_iff (a : ℝ) {T₁ : ℝ} (hT : 0 ≤ T₁) (f : fvb_Path T₁) (x : ℝ) :
    fvb_tauP a T₁ hT f ≤ x ↔ (0 ≤ x ∧ f ∉ fvb_E T₁ a T₁) ∨ f ∈ fvb_E T₁ a x := by
  unfold fvb_tauP
  set S := {u | 0 ≤ u ∧ a ≤ (f (projIcc 0 T₁ hT u)).1} with hSdef
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw0, hw⟩ := hne
    have hbdd : BddBelow S := ⟨0, fun u hu => hu.1⟩
    have hcl : IsClosed S := (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (continuous_fst.comp (f.continuous.comp continuous_projIcc)))
    have hmem : sInf S ∈ S := hcl.csInf_mem ⟨w, hw0, hw⟩ hbdd
    have hmin : min w T₁ ∈ S := by
      refine ⟨le_min hw0 hT, ?_⟩
      rcases le_total w T₁ with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h, projIcc_right, ← projIcc_of_right_le _ h]
    have hle : sInf S ≤ T₁ := (csInf_le hbdd hmin).trans (min_le_right _ _)
    have hE : f ∈ fvb_E T₁ a T₁ := ⟨projIcc 0 T₁ hT w, (projIcc 0 T₁ hT w).2.2, hw⟩
    constructor
    · intro hx
      right
      refine ⟨⟨sInf S, hmem.1, hle⟩, hx, ?_⟩
      rw [← projIcc_of_mem hT ⟨hmem.1, hle⟩]; exact hmem.2
    · rintro (⟨_, hn⟩ | ⟨u, hux, hu⟩)
      · exact absurd hE hn
      · exact (csInf_le hbdd ⟨u.2.1, by rwa [projIcc_val]⟩).trans hux
  · have hS : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hnot : ∀ y, f ∉ fvb_E T₁ a y := by
      rintro y ⟨u, -, hu⟩; exact hne ⟨u, u.2.1, by rwa [projIcc_val]⟩
    rw [hS, Real.sInf_empty]
    simp [hnot]

lemma fvb_measurable_tauP (a : ℝ) {T₁ : ℝ} (hT : 0 ≤ T₁) : Measurable (fvb_tauP a T₁ hT) := by
  refine measurable_of_Iic fun x => ?_
  have : fvb_tauP a T₁ hT ⁻¹' Iic x =
      ({_f | 0 ≤ x} ∩ (fvb_E T₁ a T₁)ᶜ) ∪ fvb_E T₁ a x := by
    ext f
    simp only [mem_preimage, mem_Iic, fvb_tauP_le_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
  rw [this]
  exact ((MeasurableSet.const _).inter (fvb_isClosed_E _ _ _).measurableSet.compl).union
    (fvb_isClosed_E _ _ _).measurableSet

/-- Evaluation of the stopped path, as a functional of the path on `[0,T₁]`. -/
def fvb_stopEval (a T₁ : ℝ) (hT : 0 ≤ T₁) (t : ℝ) (f : fvb_Path T₁) : ℝ × ℝ :=
  f (projIcc 0 T₁ hT (min t (fvb_tauP a T₁ hT f)))

lemma fvb_measurable_stopEval (a : ℝ) {T₁ : ℝ} (hT : 0 ≤ T₁) (t : ℝ) :
    Measurable (fvb_stopEval a T₁ hT t) := by
  have h1 : Measurable fun f : fvb_Path T₁ =>
      (f, projIcc 0 T₁ hT (min t (fvb_tauP a T₁ hT f))) :=
    measurable_id.prodMk (continuous_projIcc.measurable.comp
      (measurable_const.min (fvb_measurable_tauP a hT)))
  exact continuous_eval.measurable.comp h1

lemma fvb_projIcc_coe {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : (projIcc 0 s hs u : ℝ) = fvb_cl s u := by
  rw [coe_projIcc]; unfold fvb_cl; rw [min_comm]

lemma fvb_toPath_Q_proj (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : 0 < s)
    (v u : ℝ) : fvb_toPath s (fvb_Q p W s v ω) (projIcc 0 s hs.le u) = fvb_Q p W s v ω u := by
  rw [fvb_toPath_apply (fvb_Q_cont p hω hs.ne' v), fvb_projIcc_coe, fvb_Q_cl p W hs.le]

lemma fvb_tau_Q_eq (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : 0 < s)
    (v a : ℝ) :
    fvb_tau a (fvb_Q p W s v ω) = fvb_tauP a s hs.le (fvb_toPath s (fvb_Q p W s v ω)) := by
  unfold fvb_tau fvb_tauP; simp_rw [fvb_toPath_Q_proj p hω hs]

lemma fvb_stop_Q_eval (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : 0 < s)
    (v a t : ℝ) :
    fvb_stop a (fvb_Q p W s v ω) t = fvb_stopEval a s hs.le t (fvb_toPath s (fvb_Q p W s v ω)) := by
  unfold fvb_stop fvb_stopEval; rw [← fvb_tau_Q_eq p hω hs, fvb_toPath_Q_proj p hω hs]

lemma fvb_stop_Q_cont (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : 0 < s)
    (v a : ℝ) : Continuous (fvb_stop a (fvb_Q p W s v ω)) :=
  (fvb_Q_cont p hω hs.ne' v).comp (continuous_id.min continuous_const)

lemma fvb_aemeas_stopQ (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) (T : ℝ) {s : ℝ}
    (hs : 0 < s) (v a : ℝ) :
    AEMeasurable (fun ω => fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) P₂ :=
  fvb_aemeas_toPath P₂ T _ ((fvb_ae_good hW).mono fun ω hω => fvb_stop_Q_cont p hω hs v a)
    fun t => ((fvb_measurable_stopEval a hs.le t).comp_aemeasurable
      (fvb_aemeas_Q hW p s hs.ne' v)).congr
      ((fvb_ae_good hW).mono fun ω hω => (fvb_stop_Q_eval p hω hs v a t).symm)

end Ehelpers

/-! ## Group E: the bridge -/

section Qside
variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

theorem fvb_Q_param_cont (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {T : ℝ} (hT : 0 < T)
    (F : fvb_Path T →ᵇ ℝ) {s v : ℝ} (hs : 0 < s) {sj vj : ℕ → ℝ}
    (hsj : Tendsto sj atTop (𝓝 s)) (hvj : Tendsto vj atTop (𝓝 v)) :
    Tendsto (fun j => ∫ ω, F (fvb_toPath T (fvb_Q p W (sj j) (vj j) ω)) ∂P₂) atTop
      (𝓝 (∫ ω, F (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) ?_ ?_
    (integrable_const _) ?_
  · have : ∀ᶠ j in atTop, 0 < sj j := hsj.eventually (lt_mem_nhds hs)
    filter_upwards [this] with j hj
    exact (F.continuous.measurable.comp_aemeasurable
      (fvb_aemeas_Q hW p T hj.ne' (vj j))).aestronglyMeasurable
  · exact Eventually.of_forall fun j => Eventually.of_forall fun ω => F.norm_coe_le_norm _
  · filter_upwards [fvb_ae_good hW] with ω hω
    have h1 : Tendsto (fun j => (sj j, vj j)) atTop (𝓝 (s, v)) := hsj.prodMk_nhds hvj
    have h2 : Tendsto (fun j => fvb_toPath T (fvb_Q p W (sj j) (vj j) ω)) atTop
        (𝓝 (fvb_toPath T (fvb_Q p W s v ω))) :=
      by
        have h3 := (fvb_Q_contAt p hω T hs v).tendsto.comp h1
        simp only [Function.comp_def] at h3
        exact h3
    exact (F.continuous.tendsto _).comp h2

theorem fvb_maxVP_Q (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P₂, ∀ s v : ℝ, 0 < s → s ≤ T →
      fvb_maxVP (fvb_toPath T (fvb_Q p W s v ω)) = fvb_maxV s (fvb_Q p W s v ω) := by
  filter_upwards [fvb_ae_good hW] with ω hω s v hs hsT
  exact fvb_maxVP_Q_path p hω v hs hsT

theorem fvb_Q_anticonc (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval)
    (hNoAtom : ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0)
    {S₀ S₁ V₀ B₀ : ℝ} (hS₀ : 0 < S₀) :
    ∀ ε > 0, ∃ γ > 0, ∀ s v b : ℝ, S₀ ≤ s → s ≤ S₁ → |v| ≤ V₀ → |b| ≤ B₀ →
      (P₂ {ω | b - γ < fvb_maxV s (fvb_Q p W s v ω) ∧
        fvb_maxV s (fvb_Q p W s v ω) ≤ b + γ}).toReal < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  have hc' : ∀ j : ℕ, ∃ s v b : ℝ, S₀ ≤ s ∧ s ≤ S₁ ∧ |v| ≤ V₀ ∧ |b| ≤ B₀ ∧
      ε ≤ (P₂ {ω | b - 1 / ((j:ℝ) + 1) < fvb_maxV s (fvb_Q p W s v ω) ∧
        fvb_maxV s (fvb_Q p W s v ω) ≤ b + 1 / ((j:ℝ) + 1)}).toReal :=
    fun j => hcon _ Nat.one_div_pos_of_nat
  choose sj vj bj hs0 hs1 hv hb hP using hc'
  have hKc : IsCompact (Icc S₀ S₁ ×ˢ (Icc (-V₀) V₀ ×ˢ Icc (-B₀) B₀)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem : ∀ j, (sj j, vj j, bj j) ∈ Icc S₀ S₁ ×ˢ (Icc (-V₀) V₀ ×ˢ Icc (-B₀) B₀) := fun j =>
    ⟨⟨hs0 j, hs1 j⟩, abs_le.1 (hv j), abs_le.1 (hb j)⟩
  obtain ⟨⟨s, v, b⟩, hxK, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  have hs : 0 < s := hS₀.trans_le hxK.1.1
  have hsφ : Tendsto (fun j => sj (φ j)) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hlim
  have hvφ : Tendsto (fun j => vj (φ j)) atTop (𝓝 v) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hbφ : Tendsto (fun j => bj (φ j)) atTop (𝓝 b) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hγ : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hT : 0 < S₁ := hs.trans_le hxK.1.2
  have hsjpos : ∀ j, 0 < sj j := fun j => hS₀.trans_le (hs0 j)
  let M : ℕ → Ω₂ → ℝ := fun j ω => fvb_maxV (sj (φ j)) (fvb_Q p W (sj (φ j)) (vj (φ j)) ω)
  let A : ℕ → Set Ω₂ := fun j => {ω | bj (φ j) - 1 / ((φ j : ℝ) + 1) < M j ω ∧
    M j ω ≤ bj (φ j) + 1 / ((φ j : ℝ) + 1)}
  have hMm : ∀ j, AEMeasurable (M j) P₂ := fun j =>
    ((fvb_maxVP_cont hT.le).measurable.comp_aemeasurable
      (fvb_aemeas_Q hW p S₁ (hsjpos (φ j)).ne' (vj (φ j)))).congr
      ((fvb_ae_good hW).mono fun ω hω => fvb_maxVP_Q_path p hω _ (hsjpos _) (hs1 _))
  have hAn : ∀ j, NullMeasurableSet (A j) P₂ := fun j =>
    (hMm j).nullMeasurable measurableSet_Ioc
  choose B hBA hBm hBae using fun j => (hAn j).exists_measurable_subset_ae_eq
  have hna : ∀ᵐ ω ∂P₂, fvb_maxV s (fvb_Q p W s v ω) ≠ b :=
    (measure_eq_zero_iff_ae_notMem.1 (hNoAtom s hs v b)).mono fun ω h => h
  have hlimB : Tendsto (fun j => P₂ (B j)) atTop (𝓝 (P₂ ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      hBm ?_
    filter_upwards [fvb_ae_good hW, hna] with ω hω hne
    have hconv : Tendsto (fun j => M j ω) atTop (𝓝 (fvb_maxV s (fvb_Q p W s v ω))) := by
      have h1 : Tendsto (fun j => (sj (φ j), vj (φ j))) atTop (𝓝 (s, v)) := hsφ.prodMk_nhds hvφ
      have h2 := (fvb_Q_contAt p hω S₁ hs v).tendsto.comp h1
      have h3 := ((fvb_maxVP_cont hT.le).tendsto _).comp h2
      simp only [Function.comp_def] at h3
      rw [← fvb_maxVP_Q_path p hω v hs hxK.1.2]
      refine h3.congr fun j => ?_
      exact fvb_maxVP_Q_path p hω _ (hsjpos _) (hs1 _)
    have hd : 0 < |fvb_maxV s (fvb_Q p W s v ω) - b| := abs_pos.2 (sub_ne_zero.2 hne)
    have hk1 : ∀ᶠ j in atTop, |(M j ω - bj (φ j)) - (fvb_maxV s (fvb_Q p W s v ω) - b)| <
        |fvb_maxV s (fvb_Q p W s v ω) - b| / 2 := by
      have := (Metric.tendsto_nhds.1 (hconv.sub hbφ)) _ (half_pos hd)
      exact this.mono fun j hj => by rwa [Real.dist_eq] at hj
    have hk2 : ∀ᶠ j in atTop, 1 / ((φ j : ℝ) + 1) < |fvb_maxV s (fvb_Q p W s v ω) - b| / 2 :=
      hγ.eventually (gt_mem_nhds (half_pos hd))
    filter_upwards [hk1, hk2] with j h1 h2
    simp only [mem_empty_iff_false, iff_false]
    intro hj
    obtain ⟨ha1, ha2⟩ := hBA j hj
    have h3 : |M j ω - bj (φ j)| ≤ 1 / ((φ j : ℝ) + 1) := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := abs_sub_abs_le_abs_sub (fvb_maxV s (fvb_Q p W s v ω) - b) (M j ω - bj (φ j))
    rw [abs_sub_comm] at h1
    linarith
  have h5 : Tendsto (fun j => (P₂ (B j)).toReal) atTop (𝓝 0) := by
    rw [measure_empty] at hlimB
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlimB
  have h6 : ∀ j, ε ≤ (P₂ (B j)).toReal := fun j => by
    rw [measure_congr (hBae j)]; exact hP (φ j)
  linarith [ge_of_tendsto' h5 h6]

end Qside
end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

section QStop
variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

lemma fvb_tau_nonneg (a : ℝ) (f : ℝ → ℝ × ℝ) : 0 ≤ fvb_tau a f :=
  Real.sInf_nonneg fun _ hx => hx.1

lemma fvb_tau_le {a : ℝ} {f : ℝ → ℝ × ℝ} {u : ℝ} (hu : 0 ≤ u) (ha : a ≤ (f u).1) :
    fvb_tau a f ≤ u :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hu, ha⟩

lemma fvb_tau_mem {a : ℝ} {f : ℝ → ℝ × ℝ} (hf : Continuous f) {u : ℝ} (hu : 0 ≤ u)
    (ha : a ≤ (f u).1) : a ≤ (f (fvb_tau a f)).1 := by
  have hcl : IsClosed {u | 0 ≤ u ∧ a ≤ (f u).1} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (continuous_fst.comp hf))
  exact (hcl.csInf_mem ⟨u, hu, ha⟩ ⟨0, fun _ hx => hx.1⟩).2

/-- Weight bound in the prefix density. -/
lemma fvb_weight_le {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {a s u0 τ : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hu0 : u0 < s) (hτ : τ ≤ u0) (y : ℝ) :
    ((1 - a) ^ 3)⁻¹ * gJL p ((s - τ) / (1 - a) ^ 2, y) ≤ AJL p * (1 - a) / (s - u0) ^ 2 := by
  have h1a : 0 < 1 - a := by linarith
  have hst : 0 < s - τ := by linarith
  have ht : 0 < (s - τ) / (1 - a) ^ 2 := by positivity
  have hA := A_pos hp0 hp1
  have ha1' := a1_pos hp0 hp1
  have hg : gJL p ((s - τ) / (1 - a) ^ 2, y) ≤ AJL p * ((s - τ) / (1 - a) ^ 2) ^ (-2 : ℝ) := by
    refine (gJL_le_t hp0 hp1 ht y).trans ?_
    have : exp (-a1JL p / ((s - τ) / (1 - a) ^ 2)) ≤ 1 :=
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le)
    have hpos : 0 ≤ AJL p * ((s - τ) / (1 - a) ^ 2) ^ (-2 : ℝ) := by positivity
    nlinarith
  have hr : ((s - τ) / (1 - a) ^ 2) ^ (-2 : ℝ) = (1 - a) ^ 4 / (s - τ) ^ 2 := by
    rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [hr] at hg
  calc ((1 - a) ^ 3)⁻¹ * gJL p ((s - τ) / (1 - a) ^ 2, y)
      ≤ ((1 - a) ^ 3)⁻¹ * (AJL p * ((1 - a) ^ 4 / (s - τ) ^ 2)) := by gcongr
    _ = AJL p * (1 - a) / (s - τ) ^ 2 := by field_simp
    _ ≤ AJL p * (1 - a) / (s - u0) ^ 2 := by
        gcongr

lemma fvb_gJL_pos {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) {s : ℝ} (hs : 0 < s) (v : ℝ) :
    0 < gJL p (s, v) := by
  rw [gJL_pos_t hs]; have := A_pos hp0 hp1; positivity

/-- **The 3D bridge radius does not vanish before time `s`** (derived from the prefix premise). -/
lemma fvb_Q_noHit (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval} (C : Coupling p)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂) (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {s : ℝ} (hs : 0 < s) (v : ℝ) {u0 : ℝ} (hu00 : 0 < u0) (hu0 : u0 < s) :
    P₂ {ω | ∃ u ∈ Icc 0 u0, 1 ≤ (fvb_Q p W s v ω u).1} = 0 := by
  set H := {ω | ∃ u ∈ Icc 0 u0, 1 ≤ (fvb_Q p W s v ω u).1} with hH
  set K := AJL p / (s - u0) ^ 2 with hK
  have hg := fvb_gJL_pos hp0 hp1 hs v
  have key : ∀ a, 0 < a → a < 1 → gJL p (s, v) * (P₂ H).toReal ≤ K * (1 - a) := by
    intro a ha0 ha1
    set E := fvb_E u0 a u0
    have hEm : MeasurableSet E := (fvb_isClosed_E _ _ _).measurableSet
    let G : fvb_Path u0 → ℝ := E.indicator 1
    have hGm : Measurable G := measurable_one.indicator hEm
    have hFPa := hFP p hp0 hp1 C.P C.B C.hB C.hind P₂ W hW hWind s v a u0 hs ha0 ha1 hu00 G hGm
      ⟨1, fun x => by
        simp only [G, Set.indicator]; split_ifs <;> norm_num⟩
    -- LHS lower bound
    have hfm := fvb_aemeas_stopQ hW p u0 hs v a
    have hnull : NullMeasurableSet ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E)
        P₂ := hfm.nullMeasurable hEm
    have hL : ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ =
        (P₂ ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E)).toReal := by
      have : (fun ω => G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω)))) =
          ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E).indicator 1 := by
        funext ω; simp only [G, Set.indicator, Set.mem_preimage, Pi.one_apply]
      rw [this, integral_indicator₀ hnull, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def]
    have hsub : H ≤ᵐ[P₂] ((fun ω => fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ⁻¹' E) := by
      filter_upwards [fvb_ae_good hW] with ω hω
      rintro ⟨u, hu, h1⟩
      have hc := fvb_Q_cont p hω hs.ne' v
      have hau : a ≤ (fvb_Q p W s v ω u).1 := by linarith
      have hτu := fvb_tau_le hu.1 hau
      have hτ0 := fvb_tau_nonneg a (fvb_Q p W s v ω)
      show fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω)) ∈ E
      refine ⟨⟨fvb_tau a (fvb_Q p W s v ω), hτ0, hτu.trans hu.2⟩, hτu.trans hu.2, ?_⟩
      rw [fvb_toPath_apply (fvb_stop_Q_cont p hω hs v a)]
      simp only [fvb_stop, min_self]
      exact fvb_tau_mem hc hu.1 hau
    have hLb : (P₂ H).toReal ≤ ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ := by
      rw [hL]; exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    -- RHS upper bound
    have hR : ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_w C.B p ω))) *
        (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w C.B p ω)) / (1 - a) ^ 2,
          (v - (fvb_w C.B p ω (fvb_tau a (fvb_w C.B p ω))).2) / (1 - a))) ∂C.P ≤
        K * (1 - a) := by
      have h1a : 0 < 1 - a := by linarith
      have hbd : ∀ ω, G (fvb_toPath u0 (fvb_stop a (fvb_w C.B p ω))) *
          (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w C.B p ω)) / (1 - a) ^ 2,
            (v - (fvb_w C.B p ω (fvb_tau a (fvb_w C.B p ω))).2) / (1 - a))) ≤ K * (1 - a) := by
        intro ω
        set f := fvb_w C.B p ω
        by_cases hE : fvb_toPath u0 (fvb_stop a f) ∈ E
        · have hτ : fvb_tau a f ≤ u0 := by
            obtain ⟨t, ht, hat⟩ := hE
            by_cases hc : Continuous (fvb_stop a f)
            · rw [fvb_toPath_apply hc] at hat
              simp only [fvb_stop] at hat
              have h0 : 0 ≤ min (t : ℝ) (fvb_tau a f) := le_min t.2.1 (fvb_tau_nonneg a f)
              exact (fvb_tau_le h0 hat).trans ((min_le_left _ _).trans ht)
            · simp only [fvb_toPath, hc, dif_neg, not_false_eq_true] at hat
              simp at hat; linarith
          simp only [G, Set.indicator_of_mem hE, Pi.one_apply, one_mul]
          have := fvb_weight_le hp0 hp1 ha0 ha1 hu0 hτ ((v - (f (fvb_tau a f)).2) / (1 - a))
          calc _ ≤ AJL p * (1 - a) / (s - u0) ^ 2 := this
            _ = K * (1 - a) := by rw [hK]; ring
        · simp only [G, Set.indicator_of_notMem hE, zero_mul]
          have := A_pos hp0 hp1
          have : 0 < s - u0 := by linarith
          rw [hK]; positivity
      have hnn : ∀ ω, 0 ≤ G (fvb_toPath u0 (fvb_stop a (fvb_w C.B p ω))) *
          (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w C.B p ω)) / (1 - a) ^ 2,
            (v - (fvb_w C.B p ω (fvb_tau a (fvb_w C.B p ω))).2) / (1 - a))) := by
        intro ω
        refine mul_nonneg ?_ (mul_nonneg (by positivity) (gJL_nonneg hp0 hp1 _))
        simp only [G, Set.indicator]; split_ifs <;> norm_num
      calc _ ≤ ∫ _, K * (1 - a) ∂C.P :=
            integral_mono_of_nonneg (Eventually.of_forall hnn) (integrable_const _)
              (Eventually.of_forall hbd)
        _ = K * (1 - a) := by simp
    calc gJL p (s, v) * (P₂ H).toReal
        ≤ gJL p (s, v) * ∫ ω, G (fvb_toPath u0 (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ := by
          gcongr
      _ ≤ K * (1 - a) := by rw [hFPa]; exact hR
  have hlim : Tendsto (fun a : ℝ => K * (1 - a)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun a : ℝ => K * (1 - a)) (𝓝 1) (𝓝 (K * (1 - 1))) := by
      exact (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have hle : gJL p (s, v) * (P₂ H).toReal ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
    exact key a ha.1 ha.2
  have h0 : (P₂ H).toReal = 0 := le_antisymm (by
    by_contra hc; push_neg at hc; have := mul_pos hg hc; linarith) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)

/-- Pathwise: if `U < 1` on `[0,s)`, then `τ_a → s` as `a ↑ 1`. -/
lemma fvb_tau_Q_tendsto (p : unitInterval) {ω : Ω₂} (hω : fvb_good W ω) {s : ℝ} (hs : 0 < s)
    (v : ℝ) (hU : ∀ u, 0 ≤ u → u < s → (fvb_Q p W s v ω u).1 < 1) :
    Tendsto (fun a => fvb_tau a (fvb_Q p W s v ω)) (𝓝[<] 1) (𝓝 s) := by
  set f := fvb_Q p W s v ω
  have hc : Continuous f := fvb_Q_cont p hω hs.ne' v
  have hfs : (f s).1 = 1 := by
    simp only [f, fvb_Q, fvb_R, fvb_br, fvb_cl_of_le hs.le le_rfl, div_self hs.ne']
    simp
  rw [tendsto_order]
  constructor
  · intro b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun a => lt_of_lt_of_le hb0 (fvb_tau_nonneg a f)
    · obtain ⟨u1, hu1, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b)).exists_isMaxOn
        ⟨0, le_rfl, hb0⟩ (continuous_fst.comp hc).continuousOn
      have hlt : (f u1).1 < 1 := hU u1 hu1.1 (lt_of_le_of_lt hu1.2 hb)
      filter_upwards [Ioo_mem_nhdsLT hlt] with a ha
      by_contra hcon; push_neg at hcon
      have hm := fvb_tau_mem hc hs.le (show a ≤ (f s).1 by rw [hfs]; exact ha.2.le)
      have h0 := fvb_tau_nonneg a f
      have := hmax (show fvb_tau a f ∈ Icc 0 b from ⟨h0, hcon⟩)
      change (f (fvb_tau a f)).1 ≤ (f u1).1 at this
      linarith [ha.1]
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact lt_of_le_of_lt (fvb_tau_le hs.le (by rw [hfs]; exact le_of_lt ha)) hb

theorem fvb_Q_stop_conv (hFP : Imported.FirstPassageBridgePrefix) {p : unitInterval} (C : Coupling p)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hW : ∀ i, IsBrownianReal (W i) P₂) (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {s : ℝ} (hs : 0 < s) (v : ℝ) {T : ℝ} (hT : 0 < T) (F : fvb_Path T →ᵇ ℝ) :
    Tendsto (fun a => ∫ ω, F (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂) (𝓝[<] 1)
      (𝓝 (∫ ω, F (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂)) := by
  have hnh : ∀ᵐ ω ∂P₂, ∀ n : ℕ,
      ω ∉ {ω | ∃ u ∈ Icc 0 (s - s / (n + 2)), 1 ≤ (fvb_Q p W s v ω u).1} := by
    refine ae_all_iff.2 fun n => ?_
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : s / (n + 2) < s := div_lt_self hs (by linarith)
    have h2 : 0 < s / (n + 2) := div_pos hs hn
    exact measure_eq_zero_iff_ae_notMem.1
      (fvb_Q_noHit hFP C hp0 hp1 hW hWind hs v (by linarith) (by linarith))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun a =>
      (F.continuous.measurable.comp_aemeasurable (fvb_aemeas_stopQ hW p T hs v a)).aestronglyMeasurable
  · exact Eventually.of_forall fun a => Eventually.of_forall fun ω => F.norm_coe_le_norm _
  · filter_upwards [fvb_ae_good hW, hnh] with ω hω hn
    have hU : ∀ u, 0 ≤ u → u < s → (fvb_Q p W s v ω u).1 < 1 := by
      intro u hu0 hus
      obtain ⟨n, hn'⟩ := exists_nat_gt (s / (s - u))
      have hsu : 0 < s - u := by linarith
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have : u ≤ s - s / (n + 2) := by
        have : s / (n + 2) ≤ s - u := by
          rw [div_le_iff₀ hn2]
          rw [div_lt_iff₀ hsu] at hn'
          nlinarith
        linarith
      by_contra hcon; push_neg at hcon
      exact hn n ⟨u, ⟨hu0, this⟩, hcon⟩
    have hτ := fvb_tau_Q_tendsto p hω hs v hU
    set f := fvb_Q p W s v ω
    have hc : Continuous f := fvb_Q_cont p hω hs.ne' v
    let Φ : C(ℝ × Icc (0:ℝ) T, ℝ × ℝ) :=
      ⟨fun x => f (min (x.2 : ℝ) x.1), hc.comp (by fun_prop)⟩
    have hΦ : ∀ a, Φ.curry (fvb_tau a f) = fvb_toPath T (fvb_stop a f) := by
      intro a; ext t <;>
      · rw [fvb_toPath_apply (fvb_stop_Q_cont p hω hs v a)]; rfl
    have hΦs : Φ.curry s = fvb_toPath T f := by
      ext t <;>
      · rw [fvb_toPath_apply hc]
        simp only [Φ, ContinuousMap.curry_apply, ContinuousMap.coe_mk]
        have e := fvb_Q_cl p W hs.le v ω (t : ℝ)
        rw [fvb_cl, max_eq_right (le_min t.2.1 hs.le)] at e
        exact congrArg _ e
    have h2 := (Φ.curry.continuous.tendsto s).comp hτ
    rw [hΦs] at h2
    have h3 : Tendsto (fun a => fvb_toPath T (fvb_stop a f)) (𝓝[<] 1) (𝓝 (fvb_toPath T f)) := by
      refine h2.congr fun a => ?_
      simp only [Function.comp_apply, hΦ]
    exact (F.continuous.tendsto _).comp h3

end QStop
end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

theorem fvb_tail_bound (p : unitInterval) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (k : ℕ) (l : ℤ)
    (A : Set Seq) (hA : MeasurableSet A)
    (hAloc : ∀ (a : ℕ) (b : ℤ) (X X' : Seq), X ∈ EJL d a b →
      (∀ i ∈ Finset.Icc (-(a : ℤ)) (-1), X i = X' i) → X ∈ A → X' ∈ A)
    (C : ℝ≥0∞) (hC : ∀ j l', qJL p r j l' ≤ C) :
    mu p (EJL (r + d) k l ∩ {X | shiftBy (-(JH X r : ℤ)) X ∈ A}) ≤ C * mu p A := by
  set G2 : ℕ → Set Seq := fun a => ⋃ b : ℤ, A ∩ EJL d a b with hG2
  have hloc : ∀ (a : ℕ) (b : ℤ), DepOn (Finset.Icc (-(a : ℤ)) (-1)) (A ∩ EJL d a b) := by
    intro a b X X' h
    have hE := depOn_EJL d a b X X' h
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hAloc a b X X' h2 h h1, hE.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hAloc a b X' X h2 (fun i hi => (h i hi).symm) h1, hE.2 h2⟩
  have hG2d : ∀ a : ℕ, DepOn (Finset.Icc (-(a : ℤ)) (-1)) (G2 a) := fun a => depOn_iUnion (hloc a)
  have hsplit := mu_EJL_split p hr hd k l (fun _ => ∅) G2
    (fun j X X' _ => Iff.rfl) hG2d {X | shiftBy (-(JH X r : ℤ)) X ∈ A}
    (by
      intro X _ j l' _ h1 h2 h3
      right
      have hj : JH X r = j := h1.2.1
      simp only [Set.mem_ofPred_eq, hj] at h3
      exact Set.mem_iUnion.2 ⟨l - l', h3, h2⟩)
  refine hsplit.trans ?_
  have hcap : ∀ (a : ℕ) (b : ℤ), EJL d a b ∩ G2 a = A ∩ EJL d a b := by
    intro a b; ext X
    simp only [G2, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨h1, b', h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, b, h2, h1⟩
  simp only [Set.inter_empty, measure_empty, zero_mul, zero_add, hcap]
  calc ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ, qJL p r j l' * mu p (A ∩ EJL d (k - j) (l - l'))
      ≤ ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ, C * mu p (A ∩ EJL d (k - j) (l - l')) :=
        Finset.sum_le_sum fun j _ => ENNReal.tsum_le_tsum fun l' => mul_le_mul_left (hC j l') _
    _ = C * ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ, mu p (A ∩ EJL d (k - j) (l - l')) := by
        rw [Finset.mul_sum]; congr 1; funext j; rw [ENNReal.tsum_mul_left]
    _ ≤ C * mu p A := by
        gcongr
        have hmeas : ∀ (a : ℕ) (b : ℤ), MeasurableSet (A ∩ EJL d a b) := fun a b => (hloc a b).measurableSet
        have hdisj_l : ∀ j, Pairwise (Function.onFun Disjoint
            fun l' : ℤ => A ∩ EJL d (k - j) (l - l')) := by
          intro j l1 l2 hne
          refine Set.disjoint_left.2 fun X h1 h2 => hne ?_
          have := h1.2.2.2.symm.trans h2.2.2.2; omega
        calc ∑ j ∈ Finset.Ico 1 k, ∑' l' : ℤ, mu p (A ∩ EJL d (k - j) (l - l'))
            = ∑ j ∈ Finset.Ico 1 k, mu p (⋃ l' : ℤ, A ∩ EJL d (k - j) (l - l')) :=
              Finset.sum_congr rfl fun j _ =>
                (measure_iUnion (hdisj_l j) fun l' => hmeas _ _).symm
          _ = mu p (⋃ j ∈ Finset.Ico 1 k, ⋃ l' : ℤ, A ∩ EJL d (k - j) (l - l')) := by
              rw [measure_biUnion_finset]
              · intro j1 hj1 j2 hj2 hne
                refine Set.disjoint_left.2 fun X h1 h2 => hne ?_
                simp only [Set.mem_iUnion] at h1 h2
                obtain ⟨_, h1⟩ := h1; obtain ⟨_, h2⟩ := h2
                have := h1.2.2.1.symm.trans h2.2.2.1
                simp only [Finset.coe_Ico, Set.mem_Ico] at hj1 hj2
                omega
              · exact fun j _ => MeasurableSet.iUnion fun l' => hmeas _ _
          _ ≤ mu p A := measure_mono (by
              intro X hX
              simp only [Set.mem_iUnion] at hX
              obtain ⟨_, _, _, h⟩ := hX; exact h.1)

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn indep_inter)

/-! ## Assembly: discrete estimates -/

lemma fvb_measurable_G {T : ℝ} (F : fvb_Path T →ᵇ ℝ) (m r : ℕ) :
    Measurable fun X => F (fvb_toPath T (fvb_path X m (JH X r))) :=
  F.continuous.measurable.comp (fvb_measurable_path T m r)

lemma fvb_measurable_h (p : unitInterval) (r d k : ℕ) (l : ℤ) :
    Measurable fun X : Seq => (if 1 ≤ JH X r ∧ JH X r < k then
      (qJL p d (k - JH X r) (l - LH X r)).toReal else 0) := by
  have : (fun X : Seq => (if 1 ≤ JH X r ∧ JH X r < k then
      (qJL p d (k - JH X r) (l - LH X r)).toReal else 0)) =
      (fun z : ℕ × ℤ => if 1 ≤ z.1 ∧ z.1 < k then (qJL p d (k - z.1) (l - z.2)).toReal else 0) ∘
        fun X => (JH X r, LH X r) := rfl
  rw [this]
  exact (measurable_of_countable _).comp (measurable_JHLH r)

/-- The local event for the tail of the path. -/
lemma fvb_tailset_loc {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    ∀ (a : ℕ) (b : ℤ) (X X' : Seq), X ∈ EJL d a b →
      (∀ i ∈ Finset.Icc (-(a : ℤ)) (-1), X i = X' i) →
      X ∈ {X : Seq | c < fvb_maxD X (JH X d)} → X' ∈ {X : Seq | c < fvb_maxD X (JH X d)} := by
  intro a b X X' hX h hA
  have hE := (depOn_EJL d a b X X' h).1 hX
  simp only [Set.mem_ofPred_eq] at hA ⊢
  rw [hE.2.1]; rw [hX.2.1] at hA
  have : fvb_maxD X' a = fvb_maxD X a := by
    unfold fvb_maxD
    refine Finset.sup'_congr _ rfl fun i hi => ?_
    have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [fvb_D, fvb_RW_local hd hX h .H hi', fvb_RW_local hd hX h .C hi']
  rwa [this]

lemma fvb_integrable_bdd {μ : Measure Seq} [IsFiniteMeasure μ] {T : ℝ} (F : fvb_Path T →ᵇ ℝ)
    {φ : Seq → fvb_Path T} (hφ : Measurable φ) : Integrable (fun X => F (φ X)) μ :=
  Integrable.of_bound (F.continuous.measurable.comp hφ).aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun X => F.norm_coe_le_norm _)

/-- Comparison of `P_m` with the path stopped at the `r`-th record, on the conditioning event. -/
lemma fvb_tail_compare (p : unitInterval) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (k : ℕ) (l : ℤ)
    {T : ℝ} (F : fvb_Path T →ᵇ ℝ) (hF : LipschitzWith 1 F) {δ : ℝ} (hδ : 0 ≤ δ)
    (Cr : ℝ≥0∞) (hCr : Cr ≠ ⊤) (hC : ∀ j l', qJL p r j l' ≤ Cr) :
    |∫ X in EJL (r + d) k l, F (fvb_toPath T (fvb_path X (r + d) (JH X (r + d)))) ∂(mu p) -
      ∫ X in EJL (r + d) k l, F (fvb_toPath T (fvb_path X (r + d) (JH X r))) ∂(mu p)| ≤
      δ * (mu p (EJL (r + d) k l)).toReal +
        2 * ‖F‖ * (Cr * mu p {X | δ * ((r + d : ℕ) : ℝ) < fvb_maxD X (JH X d)}).toReal := by
  set E := EJL (r + d) k l with hEdef
  set A := {X : Seq | δ * ((r + d : ℕ) : ℝ) < fvb_maxD X (JH X d)} with hAdef
  set tail := {X : Seq | shiftBy (-(JH X r : ℤ)) X ∈ A} with htail
  set S := toMeasurable (mu p) (E ∩ tail) with hS
  have hEm : MeasurableSet E := (depOn_EJL _ _ _).measurableSet
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (fvb_measurable_maxD d)
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hfi := fvb_integrable_bdd (μ := (mu p).restrict E) F (fvb_measurable_path T (r + d) (r + d))
  have hgi := fvb_integrable_bdd (μ := (mu p).restrict E) F (fvb_measurable_path T (r + d) r)
  have hpt : ∀ᵐ X ∂(mu p).restrict E,
      |F (fvb_toPath T (fvb_path X (r + d) (JH X (r + d)))) -
        F (fvb_toPath T (fvb_path X (r + d) (JH X r)))| ≤
        δ + S.indicator (fun _ => 2 * ‖F‖) X := by
    rw [ae_restrict_iff' hEm]
    filter_upwards [ae_noflex p] with X hflex hXE
    have hind0 : 0 ≤ S.indicator (fun _ => 2 * ‖F‖) X :=
      Set.indicator_nonneg (fun _ _ => by positivity) X
    by_cases hX : X ∈ tail
    · rw [Set.indicator_of_mem (subset_toMeasurable (mu p) (E ∩ tail) ⟨hXE, hX⟩)]
      have := BoundedContinuousFunction.dist_le_two_norm F
        (fvb_toPath T (fvb_path X (r + d) (JH X (r + d))))
        (fvb_toPath T (fvb_path X (r + d) (JH X r)))
      rw [Real.dist_eq] at this
      linarith
    · have hJ := fvb_JH_add hflex hr hd hXE.1
      have hle : JH X r ≤ JH X (r + d) := by omega
      have hnA : ¬ (δ * ((r + d : ℕ) : ℝ) <
          fvb_maxD (shiftBy (-(JH X r : ℤ)) X) (JH (shiftBy (-(JH X r : ℤ)) X) d)) := hX
      push Not at hnA
      have hm0 : (0 : ℝ) < ((r + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + d)
      have hdist : dist (fvb_toPath T (fvb_path X (r + d) (JH X (r + d))))
          (fvb_toPath T (fvb_path X (r + d) (JH X r))) ≤ δ := by
        refine ContinuousMap.dist_le hδ |>.2 fun t => ?_
        rw [fvb_toPath_apply (continuous_fvb_path _ _ _),
          fvb_toPath_apply (continuous_fvb_path _ _ _), dist_eq_norm]
        refine (fvb_path_diff X (r + d) hle t).trans ?_
        rw [show JH X (r + d) - JH X r = JH (shiftBy (-(JH X r : ℤ)) X) d by omega,
          div_le_iff₀ hm0]
        exact hnA
      have h1 := hF.dist_le_mul (fvb_toPath T (fvb_path X (r + d) (JH X (r + d))))
        (fvb_toPath T (fvb_path X (r + d) (JH X r)))
      rw [Real.dist_eq] at h1
      simp only [NNReal.coe_one, one_mul] at h1
      linarith
  have hbi : Integrable (fun X => δ + S.indicator (fun _ => 2 * ‖F‖) X) ((mu p).restrict E) :=
    (integrable_const _).add ((integrable_const _).indicator hSm)
  have hmain : |∫ X in E, F (fvb_toPath T (fvb_path X (r + d) (JH X (r + d)))) ∂(mu p) -
      ∫ X in E, F (fvb_toPath T (fvb_path X (r + d) (JH X r))) ∂(mu p)| ≤
      δ * (mu p E).toReal + 2 * ‖F‖ * (mu p (E ∩ tail)).toReal := by
    rw [← integral_sub hfi hgi]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (hfi.sub hgi).abs hbi hpt).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hSm),
      integral_indicator_const _ hSm, integral_const]
    simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.restrict_apply hSm, smul_eq_mul]
    have hSE : mu p (S ∩ E) = mu p (E ∩ tail) := le_antisymm
      ((measure_mono Set.inter_subset_left).trans (measure_toMeasurable _).le)
      (measure_mono fun x hx => ⟨subset_toMeasurable _ _ hx, hx.1⟩)
    rw [hSE]; ring
  refine hmain.trans ?_
  have htb := fvb_tail_bound p hr hd k l A hAm (fvb_tailset_loc hd _) Cr hC
  have hfin : Cr * mu p A ≠ ⊤ := ENNReal.mul_ne_top hCr (measure_ne_top _ _)
  have := ENNReal.toReal_mono hfin htb
  have hF0 : 0 ≤ 2 * ‖F‖ := by positivity
  nlinarith

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)

/-- The local limit theorem, as a hypothesis shape. -/
def fvb_LLT (p : unitInterval) : Prop :=
  ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ),
    |(m : ℝ) ^ 3 * (qJL p m k l).toReal -
      (if Even ((k : ℤ) + l + m) then 2 else 0) * gJL p ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m)| < ε

lemma fvb_LLT_of (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) : fvb_LLT p :=
  JH_local hSC hLC hHJ hDoney hp0 hp1

/-- Convergence of the rescaled remaining-passage density. -/
lemma fvb_h_conv {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hloc : fvb_LLT p)
    {a s v τ V : ℝ} (ha1 : a < 1)
    {M R D K J : ℕ → ℕ} {L LR : ℕ → ℤ}
    (hMD : ∀ j, M j = R j + D j) (hD : Tendsto D atTop atTop)
    (hMDr : Tendsto (fun j => (M j : ℝ) / D j) atTop (𝓝 (1 - a)⁻¹))
    (hK : Tendsto (fun j => (K j : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 s))
    (hL : Tendsto (fun j => (L j : ℝ) / M j) atTop (𝓝 v))
    (hJ : Tendsto (fun j => (J j : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 τ))
    (hLR : Tendsto (fun j => (LR j : ℝ) / M j) atTop (𝓝 V))
    (hJ1 : ∀ᶠ j in atTop, 1 ≤ J j)
    (hpar : ∀ᶠ j in atTop, J j < K j →
      Even (((K j - J j : ℕ) : ℤ) + (L j - LR j) + (D j : ℕ))) :
    Tendsto (fun j => (M j : ℝ) ^ 3 * (if 1 ≤ J j ∧ J j < K j then
        (qJL p (D j) (K j - J j) (L j - LR j)).toReal else 0)) atTop
      (𝓝 (2 * (((1 - a) ^ 3)⁻¹ * gJL p ((s - τ) / (1 - a) ^ 2, (v - V) / (1 - a))))) := by
  have h1a : 0 < 1 - a := by linarith
  set c := (1 - a)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 h1a
  have hDpos : ∀ᶠ j in atTop, 0 < D j := hD.eventually (eventually_gt_atTop 0)
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hDpos.mono fun j hj => by rw [hMD j]; omega
  set g : ℕ → ℝ := fun j => ((M j : ℝ) / D j) ^ 3 * (2 * gJL p (((K j : ℝ) - J j) / (D j : ℝ) ^ 2,
    ((L j : ℝ) - LR j) / D j)) with hg
  -- the comparison function converges
  have hgt : Tendsto g atTop
      (𝓝 (2 * (((1 - a) ^ 3)⁻¹ * gJL p ((s - τ) / (1 - a) ^ 2, (v - V) / (1 - a))))) := by
    have e1 : ∀ᶠ j in atTop, ((K j : ℝ) - J j) / (D j : ℝ) ^ 2 =
        ((K j : ℝ) / (M j : ℝ) ^ 2 - (J j : ℝ) / (M j : ℝ) ^ 2) * ((M j : ℝ) / D j) ^ 2 := by
      filter_upwards [hDpos, hMpos] with j hd hm
      have : (D j : ℝ) ≠ 0 := by positivity
      have : (M j : ℝ) ≠ 0 := by positivity
      field_simp
    have e2 : ∀ᶠ j in atTop, ((L j : ℝ) - LR j) / D j =
        ((L j : ℝ) / M j - (LR j : ℝ) / M j) * ((M j : ℝ) / D j) := by
      filter_upwards [hDpos, hMpos] with j hd hm
      have : (D j : ℝ) ≠ 0 := by positivity
      have : (M j : ℝ) ≠ 0 := by positivity
      field_simp
    have t1 : Tendsto (fun j => ((K j : ℝ) - J j) / (D j : ℝ) ^ 2) atTop (𝓝 ((s - τ) * c ^ 2)) :=
      ((hK.sub hJ).mul (hMDr.pow 2)).congr' (e1.mono fun j h => h.symm)
    have t2 : Tendsto (fun j => ((L j : ℝ) - LR j) / D j) atTop (𝓝 ((v - V) * c)) :=
      ((hL.sub hLR).mul hMDr).congr' (e2.mono fun j h => h.symm)
    have t3 := (hMDr.pow 3).mul (tendsto_const_nhds (x := (2 : ℝ)) |>.mul
      ((continuous_gJL hp0 hp1).continuousAt.tendsto.comp (t1.prodMk_nhds t2)))
    have hlim : c ^ 3 * (2 * gJL p ((s - τ) * c ^ 2, (v - V) * c)) =
        2 * (((1 - a) ^ 3)⁻¹ * gJL p ((s - τ) / (1 - a) ^ 2, (v - V) / (1 - a))) := by
      rw [hc]; simp only [inv_pow, div_eq_mul_inv]; ring
    rw [← hlim]
    exact t3
  -- the difference tends to zero
  have hdiff : Tendsto (fun j => (M j : ℝ) ^ 3 * (if 1 ≤ J j ∧ J j < K j then
      (qJL p (D j) (K j - J j) (L j - LR j)).toReal else 0) - g j) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    set B := (c + 1) ^ 3 with hB
    have hB0 : 0 < B := by positivity
    have hBlt : c ^ 3 < B := by rw [hB]; gcongr; linarith
    have hev1 := hD.eventually (hloc (ε' / (2 * B)) (by positivity))
    have hev2 := (hMDr.pow 3).eventually (gt_mem_nhds hBlt)
    filter_upwards [hev1, hev2, hJ1, hpar, hDpos] with j h1 h2 hj1 hjp hd
    rw [Real.dist_eq, sub_zero]
    have hd0 : (D j : ℝ) ≠ 0 := by positivity
    have hMD0 : 0 ≤ ((M j : ℝ) / D j) ^ 3 := by positivity
    by_cases hcase : 1 ≤ J j ∧ J j < K j
    · rw [if_pos hcase]
      have hev := hjp hcase.2
      have h1j := h1 (K j - J j) (L j - LR j)
      rw [if_pos hev] at h1j
      have hc1 : (((K j - J j : ℕ) : ℝ)) = (K j : ℝ) - J j := by
        rw [Nat.cast_sub hcase.2.le]
      have hc2 : (((L j - LR j : ℤ) : ℝ)) = (L j : ℝ) - LR j := by push_cast; ring
      rw [hc1, hc2] at h1j
      have heq : (M j : ℝ) ^ 3 * (qJL p (D j) (K j - J j) (L j - LR j)).toReal - g j =
          ((M j : ℝ) / D j) ^ 3 * ((D j : ℝ) ^ 3 * (qJL p (D j) (K j - J j) (L j - LR j)).toReal -
            2 * gJL p (((K j : ℝ) - J j) / (D j : ℝ) ^ 2, ((L j : ℝ) - LR j) / D j)) := by
        simp only [hg]; field_simp
      rw [heq, abs_mul, abs_of_nonneg hMD0]
      calc ((M j : ℝ) / D j) ^ 3 * |_| ≤ B * (ε' / (2 * B)) := by
            apply mul_le_mul h2.le h1j.le (abs_nonneg _) hB0.le
        _ < ε' := by field_simp; linarith
    · rw [if_neg hcase]
      have hKJ : K j ≤ J j := by omega
      have hnp : ((K j : ℝ) - J j) / (D j : ℝ) ^ 2 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        have : (K j : ℝ) ≤ J j := by exact_mod_cast hKJ
        linarith
      simp only [hg, gJL_nonpos_t hnp, mul_zero, sub_zero, abs_zero]
      exact hε'
  have := hdiff.add hgt
  simp only [sub_add_cancel, zero_add] at this
  exact this

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)

lemma fvb_path_congr {X X' : Seq} (m J : ℕ) (h : ∀ i ≤ J, fvb_D X' i = fvb_D X i) :
    fvb_path X' m J = fvb_path X m J := by
  funext u
  unfold fvb_path
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [h k (by omega), h (k + 1) (by omega)]

lemma fvb_G_loc {T : ℝ} (F : fvb_Path T →ᵇ ℝ) (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∀ (j : ℕ) (l' : ℤ) (X X' : Seq), X ∈ EJL r j l' →
      (∀ i ∈ Finset.Icc (-(j : ℤ)) (-1), X i = X' i) →
      F (fvb_toPath T (fvb_path X' m (JH X' r))) = F (fvb_toPath T (fvb_path X m (JH X r))) := by
  intro j l' X X' hX h
  have hE := (depOn_EJL r j l' X X' h).1 hX
  rw [hE.2.1, hX.2.1, fvb_path_congr (X := X) (X' := X') m j fun i hi => by
    simp only [fvb_D, fvb_RW_local hr hX h .H hi, fvb_RW_local hr hX h .C hi]]

/-- The prefix identity, rescaled and transported to the coupling space. -/
lemma fvb_num_identity {p : unitInterval} (C : Coupling p) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (k : ℕ) (l : ℤ) {T : ℝ} (F : fvb_Path T →ᵇ ℝ) (n : ℕ) :
    ((r + d : ℕ) : ℝ) ^ 3 * ∫ X in EJL (r + d) k l,
        F (fvb_toPath T (fvb_path X (r + d) (JH X r))) ∂(mu p) =
      ∫ ω, F (fvb_toPath T (fvb_path (C.Xs n ω) (r + d) (JH (C.Xs n ω) r))) *
        (((r + d : ℕ) : ℝ) ^ 3 * (if 1 ≤ JH (C.Xs n ω) r ∧ JH (C.Xs n ω) r < k then
          (qJL p d (k - JH (C.Xs n ω) r) (l - LH (C.Xs n ω) r)).toReal else 0)) ∂C.P := by
  have hGb : ∃ B, ∀ X, |F (fvb_toPath T (fvb_path X (r + d) (JH X r)))| ≤ B :=
    ⟨‖F‖, fun X => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _⟩
  rw [fvb_prefix_identity p hr hd k l _ (fvb_measurable_G F (r + d) r) hGb (fvb_G_loc F _ hr),
    ← integral_const_mul]
  have hΦ : Measurable fun X : Seq => ((r + d : ℕ) : ℝ) ^ 3 *
      (F (fvb_toPath T (fvb_path X (r + d) (JH X r))) *
        (if 1 ≤ JH X r ∧ JH X r < k then (qJL p d (k - JH X r) (l - LH X r)).toReal else 0)) :=
    measurable_const.mul ((fvb_measurable_G F (r + d) r).mul (fvb_measurable_h p r d k l))
  rw [← C.hlaw n, integral_map (C.hXm n).aemeasurable hΦ.aestronglyMeasurable]
  congr 1; funext ω; ring

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)

lemma fvb_ae_noflex_seq {p : unitInterval} (C : Coupling p) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂C.P, ∀ j, ∀ k, Y (C.Xs (N j) ω) k ≠ .flex :=
  ae_all_iff.2 fun j => ae_of_ae_map (C.hXm _).aemeasurable (by rw [C.hlaw (N j)]; exact ae_noflex p)

/-- Ratios for `D = M - R`. -/
lemma fvb_ratio_facts {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {M R : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (hRM : ∀ j, R j ≤ M j)
    (hR : Tendsto (fun j => (R j : ℝ) / M j) atTop (𝓝 a)) :
    Tendsto (fun j => M j - R j) atTop atTop ∧
    Tendsto (fun j => (M j : ℝ) / (M j - R j : ℕ)) atTop (𝓝 (1 - a)⁻¹) ∧
    Tendsto R atTop atTop := by
  have hMr : Tendsto (fun j => (M j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hMpos : ∀ᶠ j in atTop, (0 : ℝ) < M j := hMr.eventually (eventually_gt_atTop 0)
  have hDM : Tendsto (fun j => ((M j - R j : ℕ) : ℝ) / M j) atTop (𝓝 (1 - a)) := by
    refine (tendsto_const_nhds.sub hR).congr' ?_
    filter_upwards [hMpos] with j hj
    rw [Nat.cast_sub (hRM j)]; field_simp
  have h1a : (0 : ℝ) < 1 - a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_natCast_atTop_iff.1 ((hDM.pos_mul_atTop h1a hMr).congr' ?_)
    filter_upwards [hMpos] with j hj
    field_simp
  · refine (hDM.inv₀ h1a.ne').congr' ?_
    filter_upwards with j
    rw [inv_div]
  · refine tendsto_natCast_atTop_iff.1 ((hR.pos_mul_atTop ha0 hMr).congr' ?_)
    filter_upwards [hMpos] with j hj
    field_simp

/-- **Convergence of the rescaled prefix numerator.** -/
lemma fvb_num_conv (hLC : Imported.LevelCross) (hFP : Imported.FirstPassageBridgePrefix)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hloc : fvb_LLT p)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hup : ∀ (j k : ℕ) (l : ℤ), 1 ≤ j → (qJL p j k l).toReal ≤ C0 / ((j : ℝ) + 1) ^ 3)
    (C : Coupling p)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {T : ℝ} (hT : 0 < T) (F : fvb_Path T →ᵇ ℝ)
    {M R K : ℕ → ℕ} {L : ℕ → ℤ} (hM : Tendsto M atTop atTop) (hRM : ∀ j, R j ≤ M j)
    (hR : Tendsto (fun j => (R j : ℝ) / M j) atTop (𝓝 a)) {s v : ℝ} (hs : 0 < s)
    (hK : Tendsto (fun j => (K j : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 s))
    (hL : Tendsto (fun j => (L j : ℝ) / M j) atTop (𝓝 v))
    (hpar : ∀ j, Even ((K j : ℤ) + L j + M j)) :
    Tendsto (fun j => (M j : ℝ) ^ 3 * ∫ X in EJL (M j) (K j) (L j),
        F (fvb_toPath T (fvb_path X (M j) (JH X (R j)))) ∂(mu p)) atTop
      (𝓝 (2 * gJL p (s, v) * ∫ ω, F (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂)) := by
  obtain ⟨hD, hMDr, hRt⟩ := fvb_ratio_facts ha0 ha1 hM hRM hR
  set D : ℕ → ℕ := fun j => M j - R j with hDdef
  have hMD : ∀ j, M j = R j + D j := fun j => by simp only [hDdef]; have := hRM j; omega
  have hR1 : ∀ᶠ j in atTop, 1 ≤ R j := hRt.eventually (eventually_ge_atTop 1)
  have hD1 : ∀ᶠ j in atTop, 1 ≤ D j := hD.eventually (eventually_ge_atTop 1)
  set h : ℕ → Seq → ℝ := fun j X => (if 1 ≤ JH X (R j) ∧ JH X (R j) < K j then
    (qJL p (D j) (K j - JH X (R j)) (L j - LH X (R j))).toReal else 0) with hhdef
  set Φ : ℕ → C.Ω → ℝ := fun j ω =>
    F (fvb_toPath T (fvb_path (C.Xs (M j ^ 2) ω) (M j) (JH (C.Xs (M j ^ 2) ω) (R j)))) *
      ((M j : ℝ) ^ 3 * h j (C.Xs (M j ^ 2) ω)) with hΦ
  -- eventual identity
  have hEq : ∀ᶠ j in atTop, (M j : ℝ) ^ 3 * ∫ X in EJL (M j) (K j) (L j),
      F (fvb_toPath T (fvb_path X (M j) (JH X (R j)))) ∂(mu p) = ∫ ω, Φ j ω ∂C.P := by
    filter_upwards [hR1, hD1] with j hr hd
    have e := fvb_num_identity C hr hd (K j) (L j) F (M j ^ 2)
    rw [← hMD j] at e
    exact e
  -- the limit
  set τ : C.Ω → ℝ := fun ω => fvb_tau a (fvb_w C.B p ω)
  set lim : C.Ω → ℝ := fun ω => F (fvb_toPath T (fvb_stop a (fvb_w C.B p ω))) *
    (2 * (((1 - a) ^ 3)⁻¹ * gJL p ((s - τ ω) / (1 - a) ^ 2,
      (v - (fvb_w C.B p ω (τ ω)).2) / (1 - a))))
  have hlimint : ∫ ω, lim ω ∂C.P =
      2 * gJL p (s, v) * ∫ ω, F (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ := by
    have e := hFP p hp0 hp1 C.P C.B C.hB C.hind P₂ W hW hWind s v a T hs ha0 ha1 hT
      (fun x => F x) F.continuous.measurable
      ⟨‖F‖, fun x => by rw [← Real.norm_eq_abs]; exact F.norm_coe_le_norm _⟩
    have : (fun ω => lim ω) = fun ω => 2 * (F (fvb_toPath T (fvb_stop a (fvb_w C.B p ω))) *
        (((1 - a) ^ 3)⁻¹ * gJL p ((s - fvb_tau a (fvb_w C.B p ω)) / (1 - a) ^ 2,
          (v - (fvb_w C.B p ω (fvb_tau a (fvb_w C.B p ω))).2) / (1 - a)))) := by
      funext ω; simp only [lim, τ]; ring
    rw [this, integral_const_mul, ← e]; ring
  rw [← hlimint]
  refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
  set B := ((1 - a)⁻¹ + 1) ^ 3 with hB
  have hBlt : ((1 - a)⁻¹) ^ 3 < B := by
    rw [hB]; have : 0 < (1 - a)⁻¹ := inv_pos.2 (by linarith)
    gcongr; linarith
  have hMDB := (hMDr.pow 3).eventually (gt_mem_nhds hBlt)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖ * (C0 * B)) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun j => ?_
    exact (((fvb_measurable_G F (M j) (R j)).comp (C.hXm _)).mul
      (measurable_const.mul ((fvb_measurable_h p (R j) (D j) (K j) (L j)).comp
        (C.hXm _)))).aestronglyMeasurable
  · filter_upwards [hD1, hMDB] with j hd hmd
    refine Eventually.of_forall fun ω => ?_
    have hd0 : (0 : ℝ) < D j := by exact_mod_cast hd
    have hh0 : 0 ≤ h j (C.Xs (M j ^ 2) ω) := by
      simp only [hhdef]; split_ifs <;> simp
    have hh1 : (M j : ℝ) ^ 3 * h j (C.Xs (M j ^ 2) ω) ≤ C0 * B := by
      have : h j (C.Xs (M j ^ 2) ω) ≤ C0 / ((D j : ℝ)) ^ 3 := by
        simp only [hhdef]
        split_ifs
        · refine (hup _ _ _ hd).trans ?_
          gcongr; linarith
        · positivity
      calc (M j : ℝ) ^ 3 * h j (C.Xs (M j ^ 2) ω) ≤ (M j : ℝ) ^ 3 * (C0 / ((D j : ℝ)) ^ 3) := by
            gcongr
        _ = C0 * ((M j : ℝ) / D j) ^ 3 := by field_simp
        _ ≤ C0 * B := by
            gcongr
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) hh0)]
    exact mul_le_mul (F.norm_coe_le_norm _) hh1 (by positivity) (norm_nonneg _)
  · filter_upwards [fvb_prefix_conv hLC C ha0 ha1.le T hT hM hR,
      fvb_ae_noflex_seq C fun j => M j ^ 2] with ω hω hfl
    obtain ⟨hpath, hJ, hLR, -, hJ1⟩ := hω
    have hpar' : ∀ᶠ j in atTop, JH (C.Xs (M j ^ 2) ω) (R j) < K j →
        Even ((((K j - JH (C.Xs (M j ^ 2) ω) (R j)) : ℕ) : ℤ) +
          (L j - LH (C.Xs (M j ^ 2) ω) (R j)) + (D j : ℕ)) := by
      filter_upwards [hR1, hJ1] with j hr hj1 hlt
      have e1 := JH_LH_parity (hfl j) hr hj1
      have e2 := hpar j
      have e3 := hMD j
      rw [Int.even_iff] at e1 e2 ⊢
      omega
    have hh := fvb_h_conv hp0 hp1 hloc ha1 hMD hD hMDr hK hL hJ hLR hJ1 hpar'
    exact ((F.continuous.tendsto _).comp hpath).mul hh

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA
open Sheffield.Proved.VC (shiftBy)

/-- Denominator: `m³ P(J_m = k, L_m = l) → 2 g(s,v)` along admissible sequences. -/
lemma fvb_den_conv {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    (hloc : fvb_LLT p) {M K : ℕ → ℕ} {L : ℕ → ℤ} (hM : Tendsto M atTop atTop) {s v : ℝ}
    (hK : Tendsto (fun j => (K j : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 s))
    (hL : Tendsto (fun j => (L j : ℝ) / M j) atTop (𝓝 v))
    (hpar : ∀ j, Even ((K j : ℤ) + L j + M j)) :
    Tendsto (fun j => (M j : ℝ) ^ 3 * (mu p (EJL (M j) (K j) (L j))).toReal) atTop
      (𝓝 (2 * gJL p (s, v))) := by
  have hg : Tendsto (fun j => 2 * gJL p ((K j : ℝ) / (M j : ℝ) ^ 2, (L j : ℝ) / M j)) atTop
      (𝓝 (2 * gJL p (s, v))) :=
    tendsto_const_nhds.mul ((continuous_gJL hp0 hp1).continuousAt.tendsto.comp (hK.prodMk_nhds hL))
  have hd : Tendsto (fun j => (M j : ℝ) ^ 3 * (mu p (EJL (M j) (K j) (L j))).toReal -
      2 * gJL p ((K j : ℝ) / (M j : ℝ) ^ 2, (L j : ℝ) / M j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hM.eventually (hloc ε hε)] with j hj
    have := hj (K j) (L j)
    rw [if_pos (hpar j)] at this
    rw [Real.dist_eq, sub_zero]
    exact this
  simpa using hd.add hg

/-- **Core of `renewal_bridge`**, along a sequence. -/
lemma fvb_core (hLC : Imported.LevelCross) (hFP : Imported.FirstPassageBridgePrefix)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) (hloc : fvb_LLT p)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hup : ∀ (j k : ℕ) (l : ℤ), 1 ≤ j → (qJL p j k l).toReal ≤ C0 / ((j : ℝ) + 1) ^ 3)
    (C : Coupling p)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {T : ℝ} (hT : 0 < T) (F : fvb_Path T →ᵇ ℝ) (hF : LipschitzWith 1 F)
    {M K : ℕ → ℕ} {L : ℕ → ℤ} (hM : Tendsto M atTop atTop) {s v : ℝ} (hs : 0 < s)
    (hK : Tendsto (fun j => (K j : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 s))
    (hL : Tendsto (fun j => (L j : ℝ) / M j) atTop (𝓝 v))
    (hpar : ∀ j, Even ((K j : ℤ) + L j + M j)) :
    Tendsto (fun j => fvb_condE p (M j) (K j) (L j)
        (fun X => F (fvb_toPath T (fvb_path X (M j) (JH X (M j)))))) atTop
      (𝓝 (∫ ω, F (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂)) := by
  set I := ∫ ω, F (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂ with hI
  set g := gJL p (s, v) with hgdef
  have hg : 0 < g := fvb_gJL_pos hp0 hp1 hs v
  have hden := fvb_den_conv hp0 hp1 hloc hM hK hL hpar
  rw [Metric.tendsto_nhds]
  intro η hη
  set nF := ‖F‖ with hnF
  have hnF0 : 0 ≤ nF := norm_nonneg _
  set θ := η * g / (64 * (nF + 1) * (C0 + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨x, hx0, hxt⟩ := fvb_tight hLC C θ hθ0
  set δ := η / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  -- choice of the level `a`
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ),
      dist (∫ ω, F (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂) I < η / 4 ∧
      a ∈ Ioo (max (1 / 2) (1 - δ / x)) 1 := by
    refine ((Metric.tendsto_nhds.1 (fvb_Q_stop_conv hFP C hp0 hp1 hW hWind hs v hT F))
      (η / 4) (by positivity)).and (Ioo_mem_nhdsLT ?_)
    refine max_lt (by norm_num) ?_
    have : 0 < δ / x := by positivity
    linarith
  obtain ⟨a, haI, haIoo⟩ := hev.exists
  have ha12 : 1 / 2 < a := (le_max_left _ _).trans_lt haIoo.1
  have hax : 1 - δ / x < a := (le_max_right _ _).trans_lt haIoo.1
  have ha1 : a < 1 := haIoo.2
  have ha0 : 0 < a := by linarith
  set Ia := ∫ ω, F (fvb_toPath T (fvb_stop a (fvb_Q p W s v ω))) ∂P₂ with hIa
  -- the record index
  set R : ℕ → ℕ := fun j => ⌊a * M j⌋₊ with hRdef
  have hMr : Tendsto (fun j => (M j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hR : Tendsto (fun j => (R j : ℝ) / M j) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha0.le).comp hMr
  have hRM : ∀ j, R j ≤ M j := fun j => by
    simp only [hRdef]
    have : a * (M j : ℝ) ≤ M j := by nlinarith [(Nat.cast_nonneg (M j) : (0 : ℝ) ≤ M j)]
    exact_mod_cast (Nat.floor_le (by positivity)).trans this
  obtain ⟨hD, hMDr, hRt⟩ := fvb_ratio_facts ha0 ha1 hM hRM hR
  set D : ℕ → ℕ := fun j => M j - R j with hDdef
  have hMD : ∀ j, M j = R j + D j := fun j => by simp only [hDdef]; have := hRM j; omega
  have hnum := fvb_num_conv hLC hFP hp0 hp1 hloc hC0 hup C P₂ W hW hWind ha0 ha1 hT F hM hRM hR
    hs hK hL hpar
  have hratio := hnum.div hden (by positivity)
  have hlimr : 2 * g * Ia / (2 * g) = Ia := by field_simp
  rw [hlimr] at hratio
  -- eventual facts
  have hxd : x / δ < (1 - a)⁻¹ := by
    have h1a : 0 < 1 - a := by linarith
    rw [lt_inv_comm₀ (by positivity) h1a, inv_div]; linarith
  have hev1 := hMDr.eventually (lt_mem_nhds hxd)
  have hev2 := hden.eventually (lt_mem_nhds (show g < 2 * g by linarith))
  have hev3 := (Metric.tendsto_nhds.1 hratio) (η / 4) (by positivity)
  have hev4 := hD.eventually hxt
  have hR1 : ∀ᶠ j in atTop, 1 ≤ R j := hRt.eventually (eventually_ge_atTop 1)
  have hD1 : ∀ᶠ j in atTop, 1 ≤ D j := hD.eventually (eventually_ge_atTop 1)
  filter_upwards [hev1, hev2, hev3, hev4, hR1, hD1] with j h1 h2 h3 h4 hr hd
  set Q := (mu p (EJL (M j) (K j) (L j))).toReal with hQ
  set Ef := ∫ X in EJL (M j) (K j) (L j), F (fvb_toPath T (fvb_path X (M j) (JH X (M j)))) ∂(mu p)
    with hEf
  set Eg := ∫ X in EJL (M j) (K j) (L j), F (fvb_toPath T (fvb_path X (M j) (JH X (R j)))) ∂(mu p)
    with hEg
  have hMpos : (0 : ℝ) < M j := by
    have : 1 ≤ M j := by rw [hMD j]; omega
    exact_mod_cast this
  have hDpos : (0 : ℝ) < ((M j - R j : ℕ) : ℝ) := by exact_mod_cast hd
  have hQpos : 0 < Q := by
    by_contra hc; push Not at hc
    have : (M j : ℝ) ^ 3 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  -- tail comparison
  set c := C0 / ((R j : ℝ) + 1) ^ 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hC : ∀ j' l', qJL p (R j) j' l' ≤ ENNReal.ofReal c := fun j' l' =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc0).2 (hup _ _ _ hr)
  have hcmp := fvb_tail_compare p hr hd (K j) (L j) F hF hδ0.le (ENNReal.ofReal c)
    ENNReal.ofReal_ne_top hC
  rw [← hMD j] at hcmp
  have hA : (mu p {X | δ * (M j : ℝ) < fvb_maxD X (JH X (D j))}).toReal ≤ θ := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) h4.le
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have : x * ((M j - R j : ℕ) : ℝ) < δ * M j := by
      rw [lt_div_iff₀ hDpos] at h1
      have := mul_lt_mul_of_pos_left h1 hδ0
      rw [show δ * (x / δ * ((M j - R j : ℕ) : ℝ)) = x * ((M j - R j : ℕ) : ℝ) by
        field_simp] at this
      exact this
    exact lt_trans this hX
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at hcmp
  have hcmp' : |Ef - Eg| ≤ δ * Q + 2 * nF * (c * θ) := by
    refine hcmp.trans ?_
    gcongr
  -- size of the tail term
  have hR1' : (M j : ℝ) / 2 < (R j : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (a * (M j : ℝ))
    simp only [hRdef]
    nlinarith
  have hRQ : g / 8 ≤ ((R j : ℝ) + 1) ^ 3 * Q := by
    have h5 : ((M j : ℝ) / 2) ^ 3 ≤ ((R j : ℝ) + 1) ^ 3 := by
      gcongr
    have h6 : ((M j : ℝ) / 2) ^ 3 * Q ≤ ((R j : ℝ) + 1) ^ 3 * Q :=
      mul_le_mul_of_nonneg_right h5 hQpos.le
    have : ((M j : ℝ) / 2) ^ 3 * Q = (M j : ℝ) ^ 3 * Q / 8 := by ring
    linarith
  have hcθ : 2 * nF * (c * θ) ≤ η / 4 * Q := by
    have hR0 : 0 < ((R j : ℝ) + 1) ^ 3 := by positivity
    have hc8 : c ≤ 8 * C0 * Q / g := by
      rw [hc, div_le_div_iff₀ hR0 hg]
      have := mul_le_mul_of_nonneg_left hRQ (show (0:ℝ) ≤ 8 * C0 by positivity)
      linarith
    have hθe : 2 * nF * (8 * C0 * Q / g * θ) =
        η / 4 * Q * (nF * C0 / ((nF + 1) * (C0 + 1))) := by
      rw [hθ]; field_simp; ring
    have hfrac : nF * C0 / ((nF + 1) * (C0 + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (nF + 1) * (C0 + 1) = nF * C0 + nF + C0 + 1 := by ring
      linarith
    calc 2 * nF * (c * θ) ≤ 2 * nF * (8 * C0 * Q / g * θ) := by gcongr
      _ = η / 4 * Q * (nF * C0 / ((nF + 1) * (C0 + 1))) := hθe
      _ ≤ η / 4 * Q * 1 := by gcongr
      _ = η / 4 * Q := by ring
  have hfg : |Ef / Q - Eg / Q| ≤ η / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hQpos, div_le_iff₀ hQpos]
    rw [hδ] at hcmp'
    linarith
  have hEgQ : Eg / Q = (M j : ℝ) ^ 3 * Eg / ((M j : ℝ) ^ 3 * Q) := by
    rw [mul_div_mul_left _ _ (by positivity)]
  have hcond : fvb_condE p (M j) (K j) (L j)
      (fun X => F (fvb_toPath T (fvb_path X (M j) (JH X (M j))))) = Ef / Q := rfl
  rw [hcond, Real.dist_eq]
  simp only [Pi.div_apply] at h3
  rw [Real.dist_eq, ← hEgQ] at h3
  rw [Real.dist_eq] at haI
  calc |Ef / Q - I| ≤ |Ef / Q - Eg / Q| + |Eg / Q - Ia| + |Ia - I| := by
        have := abs_sub_le (Ef / Q) (Eg / Q) I
        have := abs_sub_le (Eg / Q) Ia I
        linarith
    _ < η / 2 + η / 4 + η / 4 := by
        have := hfg; linarith
    _ = η := by ring

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

/-- `(eqn-J^H-upper-basic)` in the `qJL` form. -/
lemma fvb_upper (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ (j k : ℕ) (l : ℤ), 1 ≤ j → (qJL p j k l).toReal ≤ C0 / ((j : ℝ) + 1) ^ 3 := by
  obtain ⟨C0, hC0, hup⟩ := conv_upper hSC hLC hHJ hDoney hp0 hp1
  exact ⟨C0, hC0, fun j k l hj => by rw [qJL_eq_convPow p hj (k, l)]; exact hup j (k, l)⟩

theorem renewal_bridge (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    (hFP : Imported.FirstPassageBridgePrefix)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {S₀ S₁ V₀ : ℝ} (hS₀ : 0 < S₀) {T : ℝ} (hT : 0 < T) (F : fvb_Path T →ᵇ ℝ)
    (hF : LipschitzWith 1 F) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ), Even ((k : ℤ) + l + m) →
      S₀ ≤ (k : ℝ) / (m : ℝ) ^ 2 → (k : ℝ) / (m : ℝ) ^ 2 ≤ S₁ → |(l : ℝ) / m| ≤ V₀ →
      |fvb_condE p m k l (fun X => F (fvb_toPath T (fvb_path X m (JH X m)))) -
        ∫ ω, F (fvb_toPath T (fvb_Q p W ((k : ℝ) / (m : ℝ) ^ 2) ((l : ℝ) / m) ω)) ∂P₂| < ε := by
  intro ε hε
  obtain ⟨C⟩ := hSC p hp0 hp1
  have hloc := fvb_LLT_of hSC hLC hHJ hDoney hp0 hp1
  obtain ⟨C0, hC0, hup⟩ := fvb_upper hSC hLC hHJ hDoney hp0 hp1
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  have hex : ∀ n, ∃ kl : ℕ × ℤ, Even ((kl.1 : ℤ) + kl.2 + φ n) ∧
      S₀ ≤ (kl.1 : ℝ) / (φ n : ℝ) ^ 2 ∧ (kl.1 : ℝ) / (φ n : ℝ) ^ 2 ≤ S₁ ∧
      |(kl.2 : ℝ) / φ n| ≤ V₀ ∧
      ε ≤ |fvb_condE p (φ n) kl.1 kl.2
          (fun X => F (fvb_toPath T (fvb_path X (φ n) (JH X (φ n))))) -
        ∫ ω, F (fvb_toPath T (fvb_Q p W ((kl.1 : ℝ) / (φ n : ℝ) ^ 2) ((kl.2 : ℝ) / φ n) ω))
          ∂P₂| := by
    intro n
    have := hφP n
    push Not at this
    obtain ⟨k, l, h1, h2, h3, h4, h5⟩ := this
    exact ⟨(k, l), h1, h2, h3, h4, h5⟩
  choose kl hkl using hex
  set z : ℕ → ℝ × ℝ := fun n => ((kl n).1 / (φ n : ℝ) ^ 2, ((kl n).2 : ℝ) / φ n) with hz
  have hzK : ∀ n, z n ∈ Icc S₀ S₁ ×ˢ Icc (-V₀) V₀ := fun n =>
    ⟨⟨(hkl n).2.1, (hkl n).2.2.1⟩, abs_le.1 (hkl n).2.2.2.1⟩
  obtain ⟨z0, hz0, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hzK
  have hs : 0 < z0.1 := lt_of_lt_of_le hS₀ hz0.1.1
  set M := φ ∘ ψ
  have hM : Tendsto M atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hK : Tendsto (fun j => ((kl (ψ j)).1 : ℝ) / (M j : ℝ) ^ 2) atTop (𝓝 z0.1) :=
    (continuous_fst.tendsto z0).comp hlim
  have hL : Tendsto (fun j => ((kl (ψ j)).2 : ℝ) / M j) atTop (𝓝 z0.2) :=
    (continuous_snd.tendsto z0).comp hlim
  have hcore := fvb_core hLC hFP hp0 hp1 hloc hC0 hup C P₂ W hW hWind hT F hF hM hs hK hL
    (fun j => (hkl (ψ j)).1)
  have hpc := fvb_Q_param_cont hW p hT F hs hK hL
  have hdiff := (hcore.sub hpc)
  rw [sub_self] at hdiff
  obtain ⟨j, hj⟩ := (hdiff.eventually (Metric.ball_mem_nhds 0 hε)).exists
  have := (hkl (ψ j)).2.2.2.2
  rw [Real.dist_eq, sub_zero] at hj
  exact absurd hj (not_lt.2 this)

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

/-! ## Cutoff local limit theorem -/

/-- `N^C(J) ≤ a` iff the rescaled path has `max V ≤ a/m`. -/
lemma fvb_NC_iff {X : Seq} (hX : ∀ k, Y X k ≠ .flex) {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T)
    (hJ : (JH X m : ℝ) ≤ T * (m : ℝ) ^ 2) (a : ℕ) :
    NC X (JH X m) ≤ a ↔ fvb_maxVP (fvb_toPath T (fvb_path X m (JH X m))) ≤ (a : ℝ) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [fvb_maxVP_path X hm hT hJ]
  constructor
  · intro h i hi
    have h1 := RW_le_cB hX .C hi
    have h2 : (RW X .C i : ℤ) ≤ a := h1.trans (by exact_mod_cast h)
    have h3 : (RW X .C i : ℝ) ≤ a := by exact_mod_cast h2
    exact div_le_div_of_nonneg_right h3 hm0.le
  · intro h
    have h' : ∀ i ≤ JH X m, RW X .C i ≤ (a : ℤ) := fun i hi => by
      have := (div_le_div_iff_of_pos_right hm0).1 (h i hi)
      exact_mod_cast this
    have := cB_le_of_RW hX .C (JH X m) a (by positivity) h'
    exact_mod_cast this

/-- The truncated-ramp functional `f ↦ max 0 (min (c − max V(f)) γ)`. -/
def fvb_ramp (T c γ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ) : fvb_Path T →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun f => max 0 (min (c - fvb_maxVP f) γ))
    (continuous_const.max ((continuous_const.sub (fvb_maxVP_lip hT).continuous).min
      continuous_const)) γ
    (fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le hγ (min_le_right _ _))

lemma fvb_ramp_apply (T c γ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ) (f : fvb_Path T) :
    fvb_ramp T c γ hT hγ f = max 0 (min (c - fvb_maxVP f) γ) := rfl

lemma fvb_ramp_lip (T c γ : ℝ) (hT : 0 < T) (hγ : 0 ≤ γ) :
    LipschitzWith 1 (fvb_ramp T c γ hT hγ) := by
  have h1 : LipschitzWith 1 fun f : fvb_Path T => c - fvb_maxVP f := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    have := (fvb_maxVP_lip hT).dist_le_mul f g
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this ⊢
    rw [show c - fvb_maxVP f - (c - fvb_maxVP g) = -(fvb_maxVP f - fvb_maxVP g) by ring, abs_neg]
    exact this
  exact (h1.min_const γ).const_max 0

lemma fvb_ramp_le {x c γ : ℝ} (hγ : 0 ≤ γ) :
    max 0 (min (c - x) γ) ≤ γ * (if x ≤ c then 1 else 0) := by
  split_ifs with h
  · rw [mul_one]; exact max_le hγ (min_le_right _ _)
  · push Not at h; rw [mul_zero]; exact max_le le_rfl ((min_le_left _ _).trans (by linarith))

lemma fvb_ramp_ge {x c γ : ℝ} (hγ : 0 ≤ γ) :
    γ * (if x ≤ c - γ then 1 else 0) ≤ max 0 (min (c - x) γ) := by
  split_ifs with h
  · rw [mul_one]; exact (le_min (by linarith) le_rfl).trans (le_max_right _ _)
  · rw [mul_zero]; exact le_max_left _ _

lemma fvb_condE_mono (p : unitInterval) (m k : ℕ) (l : ℤ) {f g : Seq → ℝ}
    (hf : Integrable f (mu p)) (hg : Integrable g (mu p)) (h : ∀ X, f X ≤ g X) :
    fvb_condE p m k l f ≤ fvb_condE p m k l g := by
  unfold fvb_condE
  exact div_le_div_of_nonneg_right (setIntegral_mono hf.integrableOn hg.integrableOn h)
    ENNReal.toReal_nonneg

lemma fvb_condE_mul (p : unitInterval) (m k : ℕ) (l : ℤ) (γ : ℝ) (f : Seq → ℝ) :
    fvb_condE p m k l (fun X => γ * f X) = γ * fvb_condE p m k l f := by
  unfold fvb_condE; rw [integral_const_mul, mul_div_assoc]

/-- The measure of the conditioning event intersected with a measurable set. -/
lemma fvb_measure_eq_condE (p : unitInterval) (m k : ℕ) (l : ℤ) {Z : Set Seq}
    (hZ : MeasurableSet Z) :
    (mu p (EJL m k l ∩ Z)).toReal =
      (mu p (EJL m k l)).toReal * fvb_condE p m k l (Z.indicator 1) := by
  have hE : MeasurableSet (EJL m k l) := (depOn_EJL _ _ _).measurableSet
  unfold fvb_condE
  rw [integral_indicator_one hZ, measureReal_def, Measure.restrict_apply hZ, Set.inter_comm]
  rcases eq_or_ne (mu p (EJL m k l)).toReal 0 with h0 | h0
  · rw [h0, zero_mul]
    have : mu p (EJL m k l) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    rw [measure_mono_null Set.inter_subset_right this]; rfl
  · field_simp

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

section QRamp
variable {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  {W : Fin 4 → ℝ≥0 → Ω₂ → ℝ}

lemma fvb_Q_set_eq (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {T s : ℝ} (hT : 0 < T)
    (hs : 0 < s) (hsT : s ≤ T) (v c : ℝ) :
    P₂ {ω | fvb_maxVP (fvb_toPath T (fvb_Q p W s v ω)) ≤ c} =
      P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ c} := by
  refine measure_congr ?_
  filter_upwards [fvb_maxVP_Q hW p hT] with ω hω
  have := hω s v hs hsT
  rw [this]

lemma fvb_Q_null (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {T s : ℝ} (hT : 0 < T)
    (hs : 0 < s) (v c : ℝ) :
    NullMeasurableSet {ω | fvb_maxVP (fvb_toPath T (fvb_Q p W s v ω)) ≤ c} P₂ :=
  (((fvb_maxVP_cont hT.le).measurable.comp_aemeasurable
    (fvb_aemeas_Q hW p T hs.ne' v))).nullMeasurable measurableSet_Iic

lemma fvb_Q_ramp_le (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {T s : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T) (v c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ ω, fvb_ramp T c γ hT hγ (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂ ≤
      γ * (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ c}).toReal := by
  set S := {ω | fvb_maxVP (fvb_toPath T (fvb_Q p W s v ω)) ≤ c}
  have hS := fvb_Q_null hW p hT hs v c
  have hi : Integrable (fun ω => fvb_ramp T c γ hT hγ (fvb_toPath T (fvb_Q p W s v ω))) P₂ :=
    Integrable.of_bound ((fvb_ramp T c γ hT hγ).continuous.measurable.comp_aemeasurable
      (fvb_aemeas_Q hW p T hs.ne' v)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => (fvb_ramp T c γ hT hγ).norm_coe_le_norm _)
  calc ∫ ω, fvb_ramp T c γ hT hγ (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂
      ≤ ∫ ω, S.indicator (fun _ => γ) ω ∂P₂ := by
        refine integral_mono hi ((integrable_const γ).indicator₀ hS) fun ω => ?_
        rw [fvb_ramp_apply]
        refine (fvb_ramp_le hγ).trans (le_of_eq ?_)
        simp only [Set.indicator, S, Set.mem_ofPred_eq]
        split_ifs <;> simp
    _ = γ * (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ c}).toReal := by
        rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, measureReal_def,
          fvb_Q_set_eq hW p hT hs hsT v c, mul_comm]

lemma fvb_Q_ramp_ge (hW : ∀ i, IsBrownianReal (W i) P₂) (p : unitInterval) {T s : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hsT : s ≤ T) (v c : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    γ * (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ c - γ}).toReal ≤
      ∫ ω, fvb_ramp T c γ hT hγ (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂ := by
  set S := {ω | fvb_maxVP (fvb_toPath T (fvb_Q p W s v ω)) ≤ c - γ}
  have hS := fvb_Q_null hW p hT hs v (c - γ)
  have hi : Integrable (fun ω => fvb_ramp T c γ hT hγ (fvb_toPath T (fvb_Q p W s v ω))) P₂ :=
    Integrable.of_bound ((fvb_ramp T c γ hT hγ).continuous.measurable.comp_aemeasurable
      (fvb_aemeas_Q hW p T hs.ne' v)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => (fvb_ramp T c γ hT hγ).norm_coe_le_norm _)
  calc γ * (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ c - γ}).toReal
      = ∫ ω, S.indicator (fun _ => γ) ω ∂P₂ := by
        rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, measureReal_def,
          fvb_Q_set_eq hW p hT hs hsT v (c - γ), mul_comm]
    _ ≤ ∫ ω, fvb_ramp T c γ hT hγ (fvb_toPath T (fvb_Q p W s v ω)) ∂P₂ := by
        refine integral_mono ((integrable_const γ).indicator₀ hS) hi fun ω => ?_
        rw [fvb_ramp_apply]
        refine le_trans (le_of_eq ?_) (fvb_ramp_ge hγ)
        simp only [Set.indicator, S, Set.mem_ofPred_eq]
        split_ifs <;> simp

end QRamp
end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

lemma fvb_prob_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B C : Set Ω} (h : A ⊆ B ∪ C) : (μ A).toReal ≤ (μ B).toReal + (μ C).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono h).trans (measure_union_le _ _))

lemma fvb_prob_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B : Set Ω} (h : A ⊆ B) : (μ A).toReal ≤ (μ B).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

lemma fvb_measurable_maxVP_path (T : ℝ) (hT : 0 < T) (m : ℕ) :
    Measurable fun X => fvb_maxVP (fvb_toPath T (fvb_path X m (JH X m))) :=
  (fvb_maxVP_cont hT.le).measurable.comp (fvb_measurable_path T m m)

/-- **Uniform conditional cutoff probabilities.** -/
lemma fvb_cut_cond (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    (hFP : Imported.FirstPassageBridgePrefix)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    (hNoAtom : ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0)
    {δ0 S V B : ℝ} (hδ0 : 0 < δ0) (hS : δ0 ≤ S) :
    ∀ ε2 > 0, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ), Even ((k : ℤ) + l + m) →
      δ0 ≤ (k : ℝ) / (m : ℝ) ^ 2 → (k : ℝ) / (m : ℝ) ^ 2 ≤ S → |(l : ℝ) / m| ≤ V →
      ∀ b : ℝ, 0 ≤ b → b ≤ B →
      |fvb_condE p m k l
          ({X | fvb_maxVP (fvb_toPath S (fvb_path X m (JH X m))) ≤ b}.indicator 1) -
        (P₂ {ω | fvb_maxV ((k : ℝ) / (m : ℝ) ^ 2)
          (fvb_Q p W ((k : ℝ) / (m : ℝ) ^ 2) ((l : ℝ) / m) ω) ≤ b}).toReal| < ε2 := by
  intro ε2 hε2
  have hT : 0 < S := lt_of_lt_of_le hδ0 hS
  obtain ⟨γ0, hγ0, hanti⟩ := fvb_Q_anticonc hW p hNoAtom (S₀ := δ0) (S₁ := S) (V₀ := V)
    (B₀ := B + 1) hδ0 (ε2 / 2) (by positivity)
  set γ := min γ0 (1 / 2) with hγdef
  have hγ : 0 < γ := lt_min hγ0 (by norm_num)
  have hγγ0 : γ ≤ γ0 := min_le_left _ _
  have hγ12 : γ ≤ 1 / 2 := min_le_right _ _
  set N := ⌈B / γ⌉₊ with hN
  set Φ : Fin (N + 3) → fvb_Path S →ᵇ ℝ := fun i => fvb_ramp S ((i : ℕ) * γ) γ hT hγ.le with hΦ
  have hev : ∀ᶠ m : ℕ in atTop, ∀ i : Fin (N + 3), ∀ (k : ℕ) (l : ℤ), Even ((k : ℤ) + l + m) →
      δ0 ≤ (k : ℝ) / (m : ℝ) ^ 2 → (k : ℝ) / (m : ℝ) ^ 2 ≤ S → |(l : ℝ) / m| ≤ V →
      |fvb_condE p m k l (fun X => Φ i (fvb_toPath S (fvb_path X m (JH X m)))) -
        ∫ ω, Φ i (fvb_toPath S (fvb_Q p W ((k : ℝ) / (m : ℝ) ^ 2) ((l : ℝ) / m) ω)) ∂P₂| <
        γ * ε2 / 4 :=
    Filter.eventually_all.2 fun i => renewal_bridge hSC hLC hHJ hDoney hFP hp0 hp1 P₂ W hW hWind
      hδ0 hT (Φ i) (fvb_ramp_lip _ _ _ _ _) (γ * ε2 / 4) (by positivity)
  filter_upwards [hev] with m hm k l hpar h1 h2 h3 b hb0 hbB
  set s := (k : ℝ) / (m : ℝ) ^ 2 with hsdef
  set v := (l : ℝ) / m with hvdef
  have hs : 0 < s := lt_of_lt_of_le hδ0 h1
  set Mx : Seq → ℝ := fun X => fvb_maxVP (fvb_toPath S (fvb_path X m (JH X m))) with hMx
  have hMxm : Measurable Mx := fvb_measurable_maxVP_path S hT m
  set Pq : ℝ → ℝ := fun c => (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ c}).toReal with hPq
  set ind : Seq → ℝ := {X | Mx X ≤ b}.indicator 1 with hind
  have hindm : Measurable ind := measurable_one.indicator (measurableSet_le hMxm measurable_const)
  have hind_int : Integrable ind (mu p) :=
    Integrable.of_bound hindm.aestronglyMeasurable 1 (Eventually.of_forall fun X => by
      simp only [ind, Set.indicator]; split_ifs <;> simp)
  have hΦint : ∀ i, Integrable (fun X => Φ i (fvb_toPath S (fvb_path X m (JH X m)))) (mu p) :=
    fun i => fvb_integrable_bdd (Φ i) (fvb_measurable_path S m m)
  -- the grid index
  set i := ⌊b / γ⌋₊ with hi
  have hi1 : (i : ℝ) * γ ≤ b := by
    have := Nat.floor_le (div_nonneg hb0 hγ.le)
    rw [← hi] at this; exact (le_div_iff₀ hγ).1 this
  have hi2 : b < ((i : ℝ) + 1) * γ := by
    have := Nat.lt_floor_add_one (b / γ)
    rw [← hi] at this; exact (div_lt_iff₀ hγ).1 this
  have hiN : i ≤ N := Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono (div_le_div_of_nonneg_right hbB hγ.le))
  set iU : Fin (N + 3) := ⟨i + 2, by omega⟩
  set iL : Fin (N + 3) := ⟨i, by omega⟩
  have hiU : ((iU : ℕ) : ℝ) * γ = ((i : ℝ) + 2) * γ := by simp [iU]
  have hiL : ((iL : ℕ) : ℝ) * γ = (i : ℝ) * γ := by simp [iL]
  have hbox := fun j => hm j k l hpar h1 h2 h3
  -- upper bound
  have hup1 : γ * fvb_condE p m k l ind ≤
      fvb_condE p m k l (fun X => Φ iU (fvb_toPath S (fvb_path X m (JH X m)))) := by
    rw [← fvb_condE_mul]
    refine fvb_condE_mono p m k l (hind_int.const_mul γ) (hΦint iU) fun X => ?_
    simp only [hΦ, fvb_ramp_apply]
    refine le_trans ?_ (fvb_ramp_ge hγ.le)
    rw [hiU]
    simp only [ind, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs with ha hb'
    all_goals first
      | (exfalso; simp only [Mx] at *; linarith)
      | (norm_num <;> linarith)
  have hup2 := fvb_Q_ramp_le hW p hT hs h2 v (((iU : ℕ) : ℝ) * γ) hγ.le
  have hup3 : Pq (((iU : ℕ) : ℝ) * γ) ≤ Pq b + ε2 / 2 := by
    refine (fvb_prob_split P₂ (B := {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ b})
      (C := {ω | (b + γ) - γ0 < fvb_maxV s (fvb_Q p W s v ω) ∧
        fvb_maxV s (fvb_Q p W s v ω) ≤ (b + γ) + γ0}) ?_).trans ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [hiU] at hω
      by_cases hc : fvb_maxV s (fvb_Q p W s v ω) ≤ b
      · exact Or.inl hc
      · right; push Not at hc; constructor <;> linarith
    · have := hanti s v (b + γ) h1 h2 h3 (by rw [abs_le]; constructor <;> linarith)
      linarith
  -- lower bound
  have hlo1 : fvb_condE p m k l (fun X => Φ iL (fvb_toPath S (fvb_path X m (JH X m)))) ≤
      γ * fvb_condE p m k l ind := by
    rw [← fvb_condE_mul]
    refine fvb_condE_mono p m k l (hΦint iL) (hind_int.const_mul γ) fun X => ?_
    simp only [hΦ, fvb_ramp_apply]
    refine (fvb_ramp_le hγ.le).trans ?_
    rw [hiL]
    simp only [ind, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs with ha hb'
    all_goals first
      | (exfalso; simp only [Mx] at *; linarith)
      | (norm_num <;> linarith)
  have hlo2 := fvb_Q_ramp_ge hW p hT hs h2 v (((iL : ℕ) : ℝ) * γ) hγ.le
  have hlo3 : Pq b ≤ Pq (((iL : ℕ) : ℝ) * γ - γ) + ε2 / 2 := by
    refine (fvb_prob_split P₂ (B := {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ ((iL : ℕ) : ℝ) * γ - γ})
      (C := {ω | (b - γ) - γ0 < fvb_maxV s (fvb_Q p W s v ω) ∧
        fvb_maxV s (fvb_Q p W s v ω) ≤ (b - γ) + γ0}) ?_).trans ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [hiL]
      by_cases hc : fvb_maxV s (fvb_Q p W s v ω) ≤ (i : ℝ) * γ - γ
      · exact Or.inl hc
      · right; push Not at hc; constructor <;> linarith
    · have := hanti s v (b - γ) h1 h2 h3 (by rw [abs_le]; constructor <;> linarith)
      linarith
  have hU := hbox iU
  have hL := hbox iL
  rw [abs_lt] at hU hL ⊢
  have hγε : 0 < γ * ε2 := by positivity
  constructor
  · -- lower
    have : γ * (Pq b - ε2 / 2) - γ * ε2 / 4 < γ * fvb_condE p m k l ind := by
      have e1 : γ * (Pq b - ε2 / 2) ≤ γ * Pq (((iL : ℕ) : ℝ) * γ - γ) := by
        gcongr; linarith
      linarith
    have : Pq b - ε2 / 2 - ε2 / 4 < fvb_condE p m k l ind := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hγ.le
      nlinarith
    simp only [ind, Mx, Pq] at this
    linarith
  · have : γ * fvb_condE p m k l ind < γ * (Pq b + ε2 / 2) + γ * ε2 / 4 := by
      have e1 : γ * Pq (((iU : ℕ) : ℝ) * γ) ≤ γ * (Pq b + ε2 / 2) := by gcongr
      linarith
    have : fvb_condE p m k l ind < Pq b + ε2 / 2 + ε2 / 4 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hγ.le
      nlinarith
    simp only [ind, Mx, Pq] at this
    linarith

end FV

namespace FV
open GMS GMS.FK2 GMS.PS GMS.XA

/-- `g(t,·) → 0` uniformly as `t ↓ 0`. -/
lemma fvb_gJL_small {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2) :
    ∀ ε > 0, ∃ δ0 > 0, ∀ t v : ℝ, 0 < t → t < δ0 → 2 * gJL p (t, v) < ε := by
  intro ε hε
  have hA := A_pos hp0 hp1
  have ha1 := a1_pos hp0 hp1
  refine ⟨ε * a1JL p ^ 3 / (12 * AJL p), by positivity, fun t v ht htδ => ?_⟩
  have h1 := gJL_le_t hp0 hp1 ht v
  have h2 := rpow_exp_le ha1 ht 3
  have h3 : t ^ (((3 : ℕ) : ℝ) - 2) = t := by norm_num
  rw [h3] at h2
  have h4 : gJL p (t, v) ≤ AJL p * ((3 : ℕ).factorial / a1JL p ^ 3 * t) := by
    calc gJL p (t, v) ≤ AJL p * t ^ (-2 : ℝ) * exp (-a1JL p / t) := h1
      _ = AJL p * (t ^ (-2 : ℝ) * exp (-a1JL p / t)) := by ring
      _ ≤ AJL p * ((3 : ℕ).factorial / a1JL p ^ 3 * t) := by gcongr
  have h5 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h5] at h4
  have h6 : t * (12 * AJL p) < ε * a1JL p ^ 3 := (lt_div_iff₀ (by positivity)).1 htδ
  have h7 : 2 * (AJL p * (6 / a1JL p ^ 3 * t)) < ε := by
    rw [show 2 * (AJL p * (6 / a1JL p ^ 3 * t)) = t * (12 * AJL p) / a1JL p ^ 3 by
      field_simp; ring, div_lt_iff₀ (by positivity)]
    exact h6
  linarith

theorem renewal_cutoff_LLT (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    (hFP : Imported.FirstPassageBridgePrefix)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    (hNoAtom : ∀ s > 0, ∀ v b : ℝ, P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) = b} = 0)
    (S V B : ℝ) :
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ) (a : ℕ), 1 ≤ k → Even ((k : ℤ) + l + m) →
      (k : ℝ) / (m : ℝ) ^ 2 ≤ S → |(l : ℝ)| / m ≤ V → (a : ℝ) / m ≤ B →
      |(m : ℝ) ^ 3 * (mu p {X | JH X m = k ∧ LH X m = l ∧ NC X (JH X m) ≤ a}).toReal -
        fvb_gcut p P₂ W ((a : ℝ) / m) ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m)| < ε := by
  intro ε hε
  have hloc := fvb_LLT_of hSC hLC hHJ hDoney hp0 hp1
  set G := 2 * AJL p / a1JL p ^ 2 with hG
  have hG0 : 0 ≤ G := by have := A_pos hp0 hp1; have := a1_pos hp0 hp1; positivity
  obtain ⟨δ0, hδ0, hsmall⟩ := fvb_gJL_small hp0 hp1 (ε / 3) (by positivity)
  set ε2 := ε / (6 * (G + 1)) with hε2
  have hε20 : 0 < ε2 := by positivity
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ), Even ((k : ℤ) + l + m) →
      δ0 ≤ (k : ℝ) / (m : ℝ) ^ 2 → (k : ℝ) / (m : ℝ) ^ 2 ≤ S → |(l : ℝ) / m| ≤ V →
      ∀ b : ℝ, 0 ≤ b → b ≤ B →
      |fvb_condE p m k l
          ({X | fvb_maxVP (fvb_toPath S (fvb_path X m (JH X m))) ≤ b}.indicator 1) -
        (P₂ {ω | fvb_maxV ((k : ℝ) / (m : ℝ) ^ 2)
          (fvb_Q p W ((k : ℝ) / (m : ℝ) ^ 2) ((l : ℝ) / m) ω) ≤ b}).toReal| < ε2 := by
    by_cases h : δ0 ≤ S
    · exact fvb_cut_cond hSC hLC hHJ hDoney hFP hp0 hp1 P₂ W hW hWind hNoAtom hδ0 h ε2 hε20
    · exact Eventually.of_forall fun m k l _ h1 h2 => absurd (h1.trans h2) h
  filter_upwards [hloc (ε / 3) (by positivity), hlarge, eventually_ge_atTop 1]
    with m hq hc hm1 k l a hk1 hpar hS hV hB
  set s := (k : ℝ) / (m : ℝ) ^ 2 with hsdef
  set v := (l : ℝ) / m with hvdef
  set b := (a : ℝ) / m with hbdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs : 0 < s := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  set Q := (mu p (EJL m k l)).toReal with hQ
  set Cset := {X | JH X m = k ∧ LH X m = l ∧ NC X (JH X m) ≤ a} with hCset
  have hq' : |(m : ℝ) ^ 3 * Q - 2 * gJL p (s, v)| < ε / 3 := by
    have := hq k l; rw [if_pos hpar] at this; exact this
  have hCsub : Cset ⊆ EJL m k l := fun X hX => ⟨hX.1 ▸ hk1, hX.1, hX.2.1⟩
  have hCQ : (mu p Cset).toReal ≤ Q := fvb_prob_mono (mu p) hCsub
  have hC0 : 0 ≤ (mu p Cset).toReal := ENNReal.toReal_nonneg
  set Pb := (P₂ {ω | fvb_maxV s (fvb_Q p W s v ω) ≤ b}).toReal with hPb
  have hPb0 : 0 ≤ Pb := ENNReal.toReal_nonneg
  have hPb1 : Pb ≤ 1 := by
    rw [hPb]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hgc : fvb_gcut p P₂ W b (s, v) = 2 * gJL p (s, v) * Pb := by
    simp only [fvb_gcut, if_pos hs]; rfl
  rw [hgc]
  have hg0 : 0 ≤ gJL p (s, v) := gJL_nonneg hp0 hp1 _
  have hgG : gJL p (s, v) ≤ G := gJL_le_bound hp0 hp1 _
  rcases lt_or_ge s δ0 with hsδ | hsδ
  · -- small `s`
    have h2g := hsmall s v hs hsδ
    have hA : (m : ℝ) ^ 3 * (mu p Cset).toReal ≤ (m : ℝ) ^ 3 * Q := by gcongr
    have hA0 : 0 ≤ (m : ℝ) ^ 3 * (mu p Cset).toReal := by positivity
    have hB0 : 0 ≤ 2 * gJL p (s, v) * Pb := by positivity
    have hB1 : 2 * gJL p (s, v) * Pb ≤ 2 * gJL p (s, v) := by
      calc 2 * gJL p (s, v) * Pb ≤ 2 * gJL p (s, v) * 1 := by gcongr
        _ = _ := by ring
    rw [abs_lt] at hq' ⊢
    constructor <;> linarith
  · -- large `s`: identify the cutoff event
    have hT : 0 < S := lt_of_lt_of_le hs hS
    set Z := {X | fvb_maxVP (fvb_toPath S (fvb_path X m (JH X m))) ≤ b} with hZ
    have hZm : MeasurableSet Z := measurableSet_le (fvb_measurable_maxVP_path S hT m)
      measurable_const
    have hCZ : mu p Cset = mu p (EJL m k l ∩ Z) := by
      refine measure_congr ?_
      filter_upwards [ae_noflex p] with X hX
      have hiff : X ∈ Cset ↔ X ∈ EJL m k l ∩ Z := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hJ : (JH X m : ℝ) ≤ S * (m : ℝ) ^ 2 := by
            rw [h1]; exact (div_le_iff₀ (by positivity)).1 hS
          exact ⟨⟨h1 ▸ hk1, h1, h2⟩, (fvb_NC_iff hX hm1 hT hJ a).1 h3⟩
        · rintro ⟨⟨h0, h1, h2⟩, h3⟩
          have hJ : (JH X m : ℝ) ≤ S * (m : ℝ) ^ 2 := by
            rw [h1]; exact (div_le_iff₀ (by positivity)).1 hS
          exact ⟨h1, h2, (fvb_NC_iff hX hm1 hT hJ a).2 h3⟩
      exact hiff
    have hid := fvb_measure_eq_condE p m k l hZm
    rw [hCZ, hid]
    set pm := fvb_condE p m k l (Z.indicator 1) with hpm
    have hpm0 : 0 ≤ pm := by
      have := fvb_condE_mono p m k l (f := fun _ => (0 : ℝ)) (g := Z.indicator 1)
        (integrable_const _) ((integrable_const _).indicator hZm)
        (fun X => Set.indicator_nonneg (fun _ _ => zero_le_one) X)
      simpa [fvb_condE, hpm] using this
    have hpm1 : pm ≤ 1 := by
      have := fvb_condE_mono p m k l (f := Z.indicator 1) (g := fun _ => (1 : ℝ))
        ((integrable_const _).indicator hZm) (integrable_const _)
        (fun X => Set.indicator_le_self' (fun _ _ => zero_le_one) X)
      refine this.trans ?_
      simp only [fvb_condE, integral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply_univ]
      exact div_self_le_one _
    have hlv : |(l : ℝ) / m| ≤ V := by rwa [abs_div, Nat.abs_cast]
    have hb0 : 0 ≤ b := by positivity
    have hcc := hc k l hpar hsδ hS hlv b hb0 hB
    have heq : (m : ℝ) ^ 3 * (Q * pm) - 2 * gJL p (s, v) * Pb =
        ((m : ℝ) ^ 3 * Q - 2 * gJL p (s, v)) * pm + 2 * gJL p (s, v) * (pm - Pb) := by ring
    rw [heq]
    have e1 : |((m : ℝ) ^ 3 * Q - 2 * gJL p (s, v)) * pm| ≤ ε / 3 := by
      rw [abs_mul, abs_of_nonneg hpm0]
      calc _ ≤ ε / 3 * 1 := mul_le_mul hq'.le hpm1 hpm0 (by positivity)
        _ = ε / 3 := by ring
    have e2 : |2 * gJL p (s, v) * (pm - Pb)| ≤ 2 * G * ε2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) hcc.le (abs_nonneg _) (by positivity)
    have e3 : 2 * G * ε2 < ε / 3 := by
      rw [hε2, show 2 * G * (ε / (6 * (G + 1))) = ε / 3 * (G / (G + 1)) by field_simp; ring]
      have : G / (G + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    calc _ ≤ |((m : ℝ) ^ 3 * Q - 2 * gJL p (s, v)) * pm| + |2 * gJL p (s, v) * (pm - Pb)| :=
          abs_add_le _ _
      _ < ε := by linarith

end FV

-- #print axioms FV.renewal_bridge
-- #print axioms FV.renewal_cutoff_LLT
