import FV.BrownianEntrance

/-!
# FV §2, Lemma `lem:bi-corner-bridge`: bridges whose endpoints approach the vertex

Item 4 of the lemma, for the wedge kernel `fva_qpol` defined by its series (`FV/BrownianKernel`).
Points are in polar coordinates `(r, θ)`; the area measure is `r dr dθ` (weights `p.1`).

* (a) Normalization of the excursion density `eq:bi-excursion-density` for every `j`, as an
  iterated integral (`fva2b_chain_eq`, `fva2b_exc_norm_iter`), by iterating the entrance law
  `fva2e_entrance`; joint (Fubini) normalization for `j = 2` (`fva2b_exc2_norm`).
* (b) Pointwise convergence of the bridge density `eq:bi-bridge-density` to the excursion density
  as `x, y → 0` in `W`, any directions (`fva2b_bridge_tendsto`, general `j`), also with bridge
  start/end times `→ 0, T` (`fva2b_bridge_tendsto_times`); from `fva_bi_corner`.
* (c) Scheffé's lemma (`fva2b_scheffe`, proven here) and total-variation convergence for
  `j = 1` (`fva2b_tv_one`), `j = 2` (`fva2b_tv_two`), general `j` (`fva2b_tv_gen`, with the joint
  normalization of the limit as an extra hypothesis).

The facts that the bridge densities are `≥ 0` and of mass `1` (Chapman–Kolmogorov and positivity
of the killed-BM transition density; Carslaw–Jaeger §14, Bañuelos–Smits 1997) are not derived from
the series: they are explicit *hypotheses* of the TV theorems (not premises/axioms).
No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
open Real MeasureTheory Set Filter Topology
noncomputable section
namespace FV

lemma fva2b_qpol_symm (ω t r θ s φ : ℝ) : fva_qpol ω t r θ s φ = fva_qpol ω t s φ r θ := by
  simp only [fva_qpol]
  have e1 : s ^ 2 + r ^ 2 = r ^ 2 + s ^ 2 := add_comm _ _
  have e2 : s * r = r * s := mul_comm _ _
  rw [e1, e2]
  refine congrArg (fun x => 2 / (ω * t) * exp (-(r ^ 2 + s ^ 2) / (2 * t)) * x) (tsum_congr fun k => ?_)
  ring

lemma fva2b_hpol_pos (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (r θ : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 ω) : 0 < fva_hpol ω r θ := by
  obtain ⟨hω0, hL1, -, hLω⟩ := fva2e_lam_facts ω hω1 hω2
  unfold fva_hpol
  have : 0 < sin (fva_lam ω * θ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hθ.1)
    (by rw [← hLω]; exact mul_lt_mul_of_pos_left hθ.2 (by linarith))
  positivity

/-- Key vertex limit: along any filter on which `r, s > 0`, angles in `(0,ω)`, `t → t₀ > 0`,
`r → r₀`, `s → s₀` and `r s → 0`, the normalized kernel `q_t(x,y)/(h(x)h(y))` tends to
`c_ω t₀^{-1-λ} e^{-(r₀²+s₀²)/(2t₀)}`. -/
theorem fva2b_norm_tendsto (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) {α : Type*} {G : Filter α}
    (t r θ s φ : α → ℝ) (t₀ r₀ s₀ : ℝ) (ht₀ : 0 < t₀)
    (hpos : ∀ᶠ a in G, 0 < r a ∧ 0 < s a ∧ θ a ∈ Ioo 0 ω ∧ φ a ∈ Ioo 0 ω)
    (ht : Tendsto t G (𝓝 t₀)) (hr : Tendsto r G (𝓝 r₀)) (hs : Tendsto s G (𝓝 s₀))
    (hrs : Tendsto (fun a => r a * s a) G (𝓝 0)) :
    Tendsto (fun a => fva_qpol ω (t a) (r a) (θ a) (s a) (φ a) /
        (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a))) G
      (𝓝 (fva_cw ω * t₀ ^ (-1 - fva_lam ω) * exp (-(r₀ ^ 2 + s₀ ^ 2) / (2 * t₀)))) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  obtain ⟨C, δ, hC, hδ, hbd⟩ := fva_bi_corner ω hω1 hω2
  set L := fva_lam ω with hLdef
  have hmin : min 2 L = L := min_eq_right (fva2e_lam_facts ω hω1 hω2).2.2.1.le
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  -- the leading part
  set E : α → ℝ := fun a => fva_cw ω * t a ^ (-1 - L) * exp (-(r a ^ 2 + s a ^ 2) / (2 * t a))
  have hE : Tendsto E G (𝓝 (fva_cw ω * t₀ ^ (-1 - L) * exp (-(r₀ ^ 2 + s₀ ^ 2) / (2 * t₀)))) := by
    refine (tendsto_const_nhds.mul (ht.rpow_const (Or.inl ht₀.ne'))).mul ?_
    exact (Real.continuous_exp.tendsto _).comp
      (((hr.pow 2).add (hs.pow 2)).neg.div (tendsto_const_nhds.mul ht) (by positivity))
  have hz : Tendsto (fun a => r a * s a / t a) G (𝓝 0) := by
    have := hrs.div ht ht₀.ne'
    rw [zero_div] at this
    exact this
  have hzL : Tendsto (fun a => (r a * s a / t a) ^ L) G (𝓝 0) := by
    have := hz.rpow_const (p := L) (Or.inr (by linarith))
    rwa [Real.zero_rpow (by linarith)] at this
  set B : α → ℝ := fun a => C * (r a * s a / t a) ^ L * (fva_cw ω * t a ^ (-1 - L))
  have hB : Tendsto B G (𝓝 0) := by
    have := (hzL.const_mul C).mul ((tendsto_const_nhds (x := fva_cw ω)).mul
      (ht.rpow_const (p := -1 - L) (Or.inl ht₀.ne')))
    simpa [B, mul_assoc] using this
  have hdiff : Tendsto (fun a => fva_qpol ω (t a) (r a) (θ a) (s a) (φ a) /
      (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)) - E a) G (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB
    have hev := hz.eventually (ge_mem_nhds hδ)
    have htp := ht.eventually (lt_mem_nhds ht₀)
    filter_upwards [hpos, hev, htp] with a ⟨hra, hsa, hθa, hφa⟩ hza hta
    have hx := fva2b_hpol_pos ω hω1 hω2 _ _ hra hθa
    have hy := fva2b_hpol_pos ω hω1 hω2 _ _ hsa hφa
    have hlead : fva_qlead ω (t a) (r a) (θ a) (s a) (φ a) =
        E a * (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)) := by
      simp only [fva_qlead, E]; ring
    have h1 := hbd (t a) (r a) (s a) (θ a) (φ a) hta (hra) hsa hθa hφa hza
    rw [hmin, hlead] at h1
    have hP : 0 < fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a) := mul_pos hx hy
    have e : fva_qpol ω (t a) (r a) (θ a) (s a) (φ a) /
        (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)) - E a =
        (fva_qpol ω (t a) (r a) (θ a) (s a) (φ a) -
          E a * (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a))) /
        (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)) := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hP, div_le_iff₀ hP]
    refine h1.trans ?_
    have hE1 : E a ≤ fva_cw ω * t a ^ (-1 - L) := by
      simp only [E]
      have : exp (-(r a ^ 2 + s a ^ 2) / (2 * t a)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (r a), sq_nonneg (s a)]) (by linarith)
      have : 0 < fva_cw ω * t a ^ (-1 - L) := by positivity
      nlinarith
    simp only [B]
    have : 0 ≤ C * (r a * s a / t a) ^ L := by positivity
    calc C * (r a * s a / t a) ^ L * (E a * (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)))
        = (C * (r a * s a / t a) ^ L) * E a * (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)) := by ring
      _ ≤ (C * (r a * s a / t a) ^ L) * (fva_cw ω * t a ^ (-1 - L)) *
          (fva_hpol ω (r a) (θ a) * fva_hpol ω (s a) (φ a)) := by gcongr
  have := hdiff.add hE
  simpa using this

/-- **Pointwise vertex limit of the bridge density, general form.** Endpoints
`x = (rx, θx)`, `y = (ry, θy)` tend to the vertex (radii `→ 0`, angles arbitrary in `(0,ω)`),
the bridge start time `a → 0` and end time `b → T`; the observation times `t₁ ≤ t_j` and the
points `z₁ = (r₁,θ₁)`, `z_j = (r_j,θ_j) ∈ W` are fixed, and `m` is the (fixed) product of the
interior kernel factors. Then
`q_{t₁-a}(x,z₁) · m · q_{b-t_j}(z_j,y) / q_{b-a}(x,y) →
  c_ω T^{1+λ} t₁^{-1-λ} (T-t_j)^{-1-λ} h(z₁) h(z_j) e^{-r₁²/(2t₁) - r_j²/(2(T-t_j))} · m`. -/
theorem fva2b_bridge_tendsto_gen (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) {α : Type*}
    {G : Filter α} (rx θx ry θy a b : α → ℝ) (T t₁ tj r₁ θ₁ rj θj m : ℝ)
    (ht₁ : 0 < t₁) (htj : tj < T) (h1j : t₁ ≤ tj)
    (hr₁ : 0 < r₁) (hθ₁ : θ₁ ∈ Ioo 0 ω) (hrj : 0 < rj) (hθj : θj ∈ Ioo 0 ω)
    (hpos : ∀ᶠ p in G, 0 < rx p ∧ 0 < ry p ∧ θx p ∈ Ioo 0 ω ∧ θy p ∈ Ioo 0 ω)
    (hrx : Tendsto rx G (𝓝 0)) (hry : Tendsto ry G (𝓝 0))
    (ha : Tendsto a G (𝓝 0)) (hb : Tendsto b G (𝓝 T)) :
    Tendsto (fun p => fva_qpol ω (t₁ - a p) (rx p) (θx p) r₁ θ₁ * m *
        fva_qpol ω (b p - tj) rj θj (ry p) (θy p) / fva_qpol ω (b p - a p) (rx p) (θx p) (ry p) (θy p))
      G (𝓝 (fva_cw ω * T ^ (1 + fva_lam ω) * t₁ ^ (-1 - fva_lam ω) * (T - tj) ^ (-1 - fva_lam ω) *
        fva_hpol ω r₁ θ₁ * fva_hpol ω rj θj * exp (-r₁ ^ 2 / (2 * t₁) - rj ^ 2 / (2 * (T - tj))) * m)) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  set L := fva_lam ω with hLdef
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  have hT : 0 < T := by linarith
  have hTj : 0 < T - tj := by linarith
  have hh₁ := fva2b_hpol_pos ω hω1 hω2 r₁ θ₁ hr₁ hθ₁
  have hhj := fva2b_hpol_pos ω hω1 hω2 rj θj hrj hθj
  set hx : α → ℝ := fun p => fva_hpol ω (rx p) (θx p)
  set hy : α → ℝ := fun p => fva_hpol ω (ry p) (θy p)
  -- the three normalized factors
  have N1 := fva2b_norm_tendsto ω hω1 hω2 (G := G) (fun p => t₁ - a p) rx θx (fun _ => r₁)
    (fun _ => θ₁) t₁ 0 r₁ ht₁ (hpos.mono fun p hp => ⟨hp.1, hr₁, hp.2.2.1, hθ₁⟩)
    (by simpa using (tendsto_const_nhds (x := t₁)).sub ha) hrx tendsto_const_nhds
    (by simpa using hrx.mul_const r₁)
  have N2 := fva2b_norm_tendsto ω hω1 hω2 (G := G) (fun p => b p - tj) ry θy (fun _ => rj)
    (fun _ => θj) (T - tj) 0 rj hTj (hpos.mono fun p hp => ⟨hp.2.1, hrj, hp.2.2.2, hθj⟩)
    (hb.sub tendsto_const_nhds) hry tendsto_const_nhds (by simpa using hry.mul_const rj)
  have N3 := fva2b_norm_tendsto ω hω1 hω2 (G := G) (fun p => b p - a p) rx θx ry θy T 0 0 hT
    hpos (by simpa using hb.sub ha) hrx hry (by simpa using hrx.mul hry)
  have hD : fva_cw ω * T ^ (-1 - L) * exp (-((0:ℝ) ^ 2 + 0 ^ 2) / (2 * T)) ≠ 0 := by positivity
  have hlim := (((N1.mul_const (fva_hpol ω r₁ θ₁)).mul_const m).mul
    (N2.mul_const (fva_hpol ω rj θj))).div N3 hD
  have hval : fva_cw ω * t₁ ^ (-1 - L) * exp (-((0:ℝ) ^ 2 + r₁ ^ 2) / (2 * t₁)) * fva_hpol ω r₁ θ₁ * m *
      (fva_cw ω * (T - tj) ^ (-1 - L) * exp (-((0:ℝ) ^ 2 + rj ^ 2) / (2 * (T - tj))) * fva_hpol ω rj θj) /
      (fva_cw ω * T ^ (-1 - L) * exp (-((0:ℝ) ^ 2 + 0 ^ 2) / (2 * T))) =
      fva_cw ω * T ^ (1 + L) * t₁ ^ (-1 - L) * (T - tj) ^ (-1 - L) *
        fva_hpol ω r₁ θ₁ * fva_hpol ω rj θj * exp (-r₁ ^ 2 / (2 * t₁) - rj ^ 2 / (2 * (T - tj))) * m := by
    have e1 : T ^ (-1 - L) = (T ^ (1 + L))⁻¹ := by
      rw [show -1 - L = -(1 + L) by ring, Real.rpow_neg hT.le]
    have e2 : exp (-r₁ ^ 2 / (2 * t₁) - rj ^ 2 / (2 * (T - tj))) =
        exp (-((0:ℝ) ^ 2 + r₁ ^ 2) / (2 * t₁)) * exp (-((0:ℝ) ^ 2 + rj ^ 2) / (2 * (T - tj))) := by
      rw [← exp_add]; congr 1; ring
    have : 0 < T ^ (1 + L) := by positivity
    rw [e1, e2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      neg_zero, zero_div, exp_zero, mul_one]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with p ⟨hrx0, hry0, hθx0, hθy0⟩
  have hxp := fva2b_hpol_pos ω hω1 hω2 _ _ hrx0 hθx0
  have hyp := fva2b_hpol_pos ω hω1 hω2 _ _ hry0 hθy0
  rw [fva2b_qpol_symm ω (b p - tj) rj θj, Pi.div_apply]
  have hH : fva_hpol ω (rx p) (θx p) * fva_hpol ω (ry p) (θy p) ≠ 0 := (mul_pos hxp hyp).ne'
  have hnum : fva_qpol ω (t₁ - a p) (rx p) (θx p) r₁ θ₁ / (fva_hpol ω (rx p) (θx p) * fva_hpol ω r₁ θ₁) *
        fva_hpol ω r₁ θ₁ * m * (fva_qpol ω (b p - tj) (ry p) (θy p) rj θj /
          (fva_hpol ω (ry p) (θy p) * fva_hpol ω rj θj) * fva_hpol ω rj θj) =
      fva_qpol ω (t₁ - a p) (rx p) (θx p) r₁ θ₁ * m * fva_qpol ω (b p - tj) (ry p) (θy p) rj θj /
        (fva_hpol ω (rx p) (θx p) * fva_hpol ω (ry p) (θy p)) := by
    field_simp
  rw [hnum, div_div_div_cancel_right₀ hH]

/-! ### The vertex filter and the `j`-time densities -/

/-- Endpoints `x = (r_x, θ_x)`, `y = (r_y, θ_y)` (polar coordinates) tending to the vertex:
`r_x, r_y → 0⁺`, angles arbitrary in `(0, ω)` (no restriction on the directions of approach). -/
def fva2b_vfilter (ω : ℝ) : Filter ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Ioo 0 ω)) ×ˢ ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Ioo 0 ω))

instance fva2b_vfilter_cg (ω : ℝ) : (fva2b_vfilter ω).IsCountablyGenerated := by
  unfold fva2b_vfilter; infer_instance

lemma fva2b_vfilter_neBot (ω : ℝ) (hω : 0 < ω) : (fva2b_vfilter ω).NeBot := by
  have : (𝓟 (Ioo (0:ℝ) ω)).NeBot := principal_neBot_iff.2 (nonempty_Ioo.2 hω)
  unfold fva2b_vfilter; infer_instance

lemma fva2b_vfilter_pos (ω : ℝ) : ∀ᶠ xy in fva2b_vfilter ω,
    0 < xy.1.1 ∧ 0 < xy.2.1 ∧ xy.1.2 ∈ Ioo 0 ω ∧ xy.2.2 ∈ Ioo 0 ω := by
  have h1 : Ioi (0:ℝ) ×ˢ Ioo 0 ω ∈ (𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Ioo 0 ω) :=
    prod_mem_prod self_mem_nhdsWithin (mem_principal_self _)
  filter_upwards [prod_mem_prod h1 h1] with xy hxy
  exact ⟨hxy.1.1, hxy.2.1, hxy.1.2, hxy.2.2⟩

lemma fva2b_vfilter_tendsto (ω : ℝ) :
    Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.1.1) (fva2b_vfilter ω) (𝓝 0) ∧
    Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => xy.2.1) (fva2b_vfilter ω) (𝓝 0) := by
  have h : Tendsto (fun p : ℝ × ℝ => p.1) ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 (Ioo 0 ω)) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  exact ⟨h.comp tendsto_fst, h.comp tendsto_snd⟩

/-- Product of the interior kernel factors `∏_{i<j} q_{t_{i+1}-t_i}(z_i, z_{i+1})`
(times `τ : Fin (j+1) → ℝ`, points `z : Fin (j+1) → ℝ × ℝ` in polar coordinates). -/
def fva2b_mid (ω : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  ∏ i : Fin j, fva_qpol ω (τ i.succ - τ i.castSucc) (z i.castSucc).1 (z i.castSucc).2
    (z i.succ).1 (z i.succ).2

/-- The killed-bridge density `eq:bi-bridge-density` of `B^T_{x,y}` at the `j+1` times `τ`. -/
def fva2b_bridge (ω T : ℝ) (x y : ℝ × ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  fva_qpol ω (τ 0) x.1 x.2 (z 0).1 (z 0).2 * fva2b_mid ω τ z *
    fva_qpol ω (T - τ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2 y.1 y.2 /
    fva_qpol ω T x.1 x.2 y.1 y.2

/-- The excursion density `eq:bi-excursion-density` at the `j+1` times `τ`. -/
def fva2b_exc (ω T : ℝ) {j : ℕ} (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) : ℝ :=
  fva_cw ω * T ^ (1 + fva_lam ω) * τ 0 ^ (-1 - fva_lam ω) * (T - τ (Fin.last j)) ^ (-1 - fva_lam ω) *
    fva_hpol ω (z 0).1 (z 0).2 * fva_hpol ω (z (Fin.last j)).1 (z (Fin.last j)).2 *
    exp (-(z 0).1 ^ 2 / (2 * τ 0) - (z (Fin.last j)).1 ^ 2 / (2 * (T - τ (Fin.last j)))) *
    fva2b_mid ω τ z

/-- **Lemma `lem:bi-corner-bridge`, pointwise part.** For fixed times `0 < τ₀ ≤ ⋯ ≤ τ_j < T` and
fixed points whose first and last lie in `W`, the bridge density converges to the excursion
density as `x, y → 0` in `W` (any directions). -/
theorem fva2b_bridge_tendsto (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T : ℝ) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) (hτ0 : 0 < τ 0)
    (hτ : τ 0 ≤ τ (Fin.last j)) (hτT : τ (Fin.last j) < T)
    (hz0 : 0 < (z 0).1 ∧ (z 0).2 ∈ Ioo 0 ω)
    (hzj : 0 < (z (Fin.last j)).1 ∧ (z (Fin.last j)).2 ∈ Ioo 0 ω) :
    Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => fva2b_bridge ω T xy.1 xy.2 τ z) (fva2b_vfilter ω)
      (𝓝 (fva2b_exc ω T τ z)) := by
  have h := fva2b_bridge_tendsto_gen ω hω1 hω2 (G := fva2b_vfilter ω) (fun xy => xy.1.1)
    (fun xy => xy.1.2) (fun xy => xy.2.1) (fun xy => xy.2.2) (fun _ => 0) (fun _ => T) T (τ 0)
    (τ (Fin.last j)) (z 0).1 (z 0).2 (z (Fin.last j)).1 (z (Fin.last j)).2 (fva2b_mid ω τ z)
    hτ0 hτT hτ hz0.1 hz0.2 hzj.1 hzj.2 (fva2b_vfilter_pos ω) (fva2b_vfilter_tendsto ω).1
    (fva2b_vfilter_tendsto ω).2 tendsto_const_nhds tendsto_const_nhds
  simp only [sub_zero] at h
  exact h

/-- **The final assertion of Lemma `lem:bi-corner-bridge`**: the same limit holds when, in
addition, the bridge starting time `a → 0` and ending time `b → T` (observation times fixed). -/
theorem fva2b_bridge_tendsto_times (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T : ℝ) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) (hτ0 : 0 < τ 0)
    (hτ : τ 0 ≤ τ (Fin.last j)) (hτT : τ (Fin.last j) < T)
    (hz0 : 0 < (z 0).1 ∧ (z 0).2 ∈ Ioo 0 ω)
    (hzj : 0 < (z (Fin.last j)).1 ∧ (z (Fin.last j)).2 ∈ Ioo 0 ω) :
    Tendsto (fun w : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        fva_qpol ω (τ 0 - w.2.1) w.1.1.1 w.1.1.2 (z 0).1 (z 0).2 * fva2b_mid ω τ z *
          fva_qpol ω (w.2.2 - τ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2 w.1.2.1 w.1.2.2 /
          fva_qpol ω (w.2.2 - w.2.1) w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2)
      (fva2b_vfilter ω ×ˢ (𝓝 0 ×ˢ 𝓝 T)) (𝓝 (fva2b_exc ω T τ z)) := by
  exact fva2b_bridge_tendsto_gen ω hω1 hω2 _ _ _ _ _ _ T (τ 0)
    (τ (Fin.last j)) (z 0).1 (z 0).2 (z (Fin.last j)).1 (z (Fin.last j)).2 (fva2b_mid ω τ z)
    hτ0 hτT hτ hz0.1 hz0.2 hzj.1 hzj.2 (tendsto_fst.eventually (fva2b_vfilter_pos ω))
    ((fva2b_vfilter_tendsto ω).1.comp tendsto_fst) ((fva2b_vfilter_tendsto ω).2.comp tendsto_fst)
    (tendsto_fst.comp tendsto_snd) (tendsto_snd.comp tendsto_snd)

/-- For one observation time the excursion density is `fva2e_exc1`. -/
lemma fva2b_exc_one (ω T t : ℝ) (z : ℝ × ℝ) :
    fva2b_exc ω T (fun _ : Fin 1 => t) (fun _ => z) = fva2e_exc1 ω T t z.1 z.2 := by
  simp [fva2b_exc, fva2e_exc1, fva2b_mid]; ring

/-! ### Normalization of the excursion density for all `j` (iterated integrals) -/

/-- The excursion density factors as `(T^{1+λ}/c_ω) g_{t₁}(z₁) · ∏ q · g_{T-t_j}(z_j)`. -/
lemma fva2b_exc_eq_g (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T : ℝ) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) (z : Fin (j + 1) → ℝ × ℝ) :
    fva2b_exc ω T τ z = T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω (τ 0) (z 0).1 (z 0).2 *
      fva2b_mid ω τ z * fva2e_g ω (T - τ (Fin.last j)) (z (Fin.last j)).1 (z (Fin.last j)).2 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  unfold fva2b_exc fva2e_g
  rw [sub_eq_add_neg (-(z 0).1 ^ 2 / (2 * τ 0)), exp_add]
  field_simp

/-- Iterated integral of the chain `g_s(z₁) q_{τ₁}(z₁,z₂) ⋯ q_{τ_k}(z_k, w)` over `z₁, …, z_k`
(area measure), innermost integral over `z₁`. The list is in reverse order: its head is the
last gap `τ_k`. -/
def fva2b_chain (ω s : ℝ) : List ℝ → ℝ × ℝ → ℝ
  | [], w => fva2e_g ω s w.1 w.2
  | τ :: l, w => ∫ p, fva2b_chain ω s l p * fva_qpol ω τ p.1 p.2 w.1 w.2 * p.1 ∂(fva2e_polar ω)

/-- Successive applications of the entrance law `eq:bi-entrance-semigroup`. -/
theorem fva2b_chain_eq (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (s : ℝ) (hs : 0 < s) :
    ∀ (l : List ℝ), (∀ τ ∈ l, 0 < τ) → ∀ w : ℝ × ℝ, 0 ≤ w.1 →
      fva2b_chain ω s l w = fva2e_g ω (s + l.sum) w.1 w.2
  | [], _, w, _ => by simp [fva2b_chain]
  | τ :: l, hl, w, hw => by
    have hτ : 0 < τ := hl τ (List.mem_cons_self ..)
    have hl' : ∀ σ ∈ l, 0 < σ := fun σ hσ => hl σ (List.mem_cons_of_mem _ hσ)
    have hsum : 0 ≤ l.sum := List.sum_nonneg fun σ hσ => (hl' σ hσ).le
    have hae : ∀ᵐ p ∂(fva2e_polar ω), fva2b_chain ω s l p * fva_qpol ω τ p.1 p.2 w.1 w.2 * p.1 =
        fva2e_g ω (s + l.sum) p.1 p.2 * fva_qpol ω τ p.1 p.2 w.1 w.2 * p.1 := by
      filter_upwards [fva2e_polar_ae ω] with p hp
      rw [fva2b_chain_eq ω hω1 hω2 s hs l hl' p (le_of_lt hp.1)]
    simp only [fva2b_chain]
    rw [integral_congr_ae hae, fva2e_entrance ω hω1 hω2 _ _ _ _ (by positivity) hτ hw,
      List.sum_cons]
    ring_nf

/-- **Normalization of `eq:bi-excursion-density` for every `j`** (as an iterated integral):
with first time `t₁ = s`, gaps `l` (reversed) and last time `t_j = s + Σ l < T`,
`∫ dz_j ∫ dz_{j-1} ⋯ ∫ dz₁ (excursion density) = 1`. By `fva2b_exc_eq_g` the excursion density
is `(T^{1+λ}/c_ω) g_{t₁}(z₁) ∏ q · g_{T-t_j}(z_j)`, whose inner `j-1` integrals are `fva2b_chain`. -/
theorem fva2b_exc_norm_iter (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T s : ℝ) (hs : 0 < s)
    (l : List ℝ) (hl : ∀ τ ∈ l, 0 < τ) (hT : s + l.sum < T) :
    ∫ p, T ^ (1 + fva_lam ω) / fva_cw ω * fva2b_chain ω s l p *
      fva2e_g ω (T - (s + l.sum)) p.1 p.2 * p.1 ∂(fva2e_polar ω) = 1 := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have hcw := fva2e_cw_pos ω hω0 (by linarith)
  have hsum : 0 ≤ l.sum := List.sum_nonneg fun σ hσ => (hl σ hσ).le
  set t := s + l.sum
  have hae : ∀ᵐ p ∂(fva2e_polar ω), T ^ (1 + fva_lam ω) / fva_cw ω * fva2b_chain ω s l p *
      fva2e_g ω (T - t) p.1 p.2 * p.1 = fva2e_exc1 ω T t p.1 p.2 * p.1 := by
    filter_upwards [fva2e_polar_ae ω] with p hp
    rw [fva2b_chain_eq ω hω1 hω2 s hs l hl p (le_of_lt hp.1), ← fva2b_exc_one]
    rw [fva2b_exc_eq_g ω hω1 hω2]
    simp only [fva2b_mid, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  rw [integral_congr_ae hae, fva2e_exc1_norm ω hω1 hω2 T t (by positivity) hT]


/-! ### Scheffé and total-variation convergence -/

/-- **Scheffé's lemma** (along a countably generated filter): nonnegative integrable densities with the
same total mass as an integrable `f`, converging to `f` a.e., converge to `f` in `L¹`. -/
theorem fva2b_scheffe {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → α → ℝ} {f : α → ℝ}
    (hFi : ∀ᶠ n in l, Integrable (F n) μ) (hF0 : ∀ᶠ n in l, ∀ᵐ a ∂μ, 0 ≤ F n a)
    (hFint : ∀ᶠ n in l, ∫ a, F n a ∂μ = ∫ a, f a ∂μ)
    (hfi : Integrable f μ) (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) l (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, |F n a - f a| ∂μ) l (𝓝 0) := by
  -- |F - f| = (F - f) + 2 (f - F)⁺
  have hpos : Tendsto (fun n => ∫ a, max (f a - F n a) 0 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
      (F := fun n a => max (f a - F n a) 0) (f := fun _ => (0:ℝ)) (fun a => |f a|)
      (hFi.mono fun n hn => ((hfi.sub hn).sup (integrable_zero _ _ μ)).aestronglyMeasurable)
      (hF0.mono fun n hn => hn.mono fun a ha => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self (f a)]) (abs_nonneg _))
      hfi.abs
      (hlim.mono fun a ha => by
        have : Tendsto (fun n => max (f a - F n a) 0) l (𝓝 (max (f a - f a) 0)) :=
          ((tendsto_const_nhds.sub ha).max tendsto_const_nhds)
        simpa using this)
    simpa using h
  have heq : ∀ᶠ n in l, ∫ a, |F n a - f a| ∂μ = 2 * ∫ a, max (f a - F n a) 0 ∂μ := by
    filter_upwards [hFi, hFint] with n hn hn'
    have hpt : ∀ a, |F n a - f a| = (F n a - f a) + 2 * max (f a - F n a) 0 := by
      intro a
      rcases le_total (F n a) (f a) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun a => F n a - f a) μ := hn.sub hfi
    have i2 : Integrable (fun a => 2 * max (f a - F n a) 0) μ :=
      ((hfi.sub hn).sup (integrable_zero _ _ μ)).const_mul 2
    rw [integral_add i1 i2, integral_sub hn hfi, hn', integral_const_mul]
    ring
  have := hpos.const_mul 2
  rw [mul_zero] at this
  exact this.congr' (heq.mono fun n hn => hn.symm)

lemma fva2b_exc1_integrable (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t : ℝ) (ht : 0 < t)
    (htT : t < T) :
    Integrable (fun p : ℝ × ℝ => fva2e_exc1 ω T t p.1 p.2 * p.1) (fva2e_polar ω) := by
  obtain ⟨hω0, hL1, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  set L := fva_lam ω with hLdef
  have hTt : 0 < T - t := by linarith
  set a := 1 / (2 * t) + 1 / (2 * (T - t)) with ha_def
  have ha : 0 < a := by positivity
  set K := fva_cw ω * T ^ (1 + L) * t ^ (-1 - L) * (T - t) ^ (-1 - L) with hK
  have hpt : ∀ᵐ p ∂(fva2e_polar ω), (K * (p.1 ^ (2 * L + 1) * exp (-a * p.1 ^ 2))) *
      sin (L * p.2) ^ 2 = fva2e_exc1 ω T t p.1 p.2 * p.1 := by
    filter_upwards [fva2e_polar_ae ω] with p hp
    have hr : 0 < p.1 := hp.1
    unfold fva2e_exc1 fva_hpol
    rw [← hLdef, mul_pow, ← Real.rpow_natCast (p.1 ^ L) 2, ← Real.rpow_mul hr.le,
      show 2 * L + 1 = L * ((2:ℕ):ℝ) + 1 by push_cast; ring, Real.rpow_add_one hr.ne', hK]
    have : -p.1 ^ 2 / (2 * t) - p.1 ^ 2 / (2 * (T - t)) = -a * p.1 ^ 2 := by rw [ha_def]; ring
    rw [this]; ring
  refine Integrable.congr ?_ hpt
  have h1 : Integrable (fun r : ℝ => K * (r ^ (2 * L + 1) * exp (-a * r ^ 2)))
      (volume.restrict (Ioi 0)) :=
    (fva2e_gaussMoment_integrable _ a (by linarith) ha).const_mul K
  have h2 : Integrable (fun θ : ℝ => sin (L * θ) ^ 2) (volume.restrict (Ioo 0 ω)) :=
    ((by fun_prop : Continuous fun θ : ℝ => sin (L * θ) ^ 2).integrableOn_Icc
      (a := 0) (b := ω)).mono_set Ioo_subset_Icc_self
  exact h1.mul_prod h2

/-- The one-time bridge density `q_t(x,z) q_{T-t}(z,y) / q_T(x,y)`. -/
def fva2b_bridge1 (ω T t : ℝ) (x y z : ℝ × ℝ) : ℝ :=
  fva2b_bridge ω T x y (fun _ : Fin 1 => t) (fun _ => z)

/-- **Lemma `lem:bi-corner-bridge`, total-variation convergence, `j = 1`.**
Hypotheses (not derived from the series here; classical, since `q` is the killed-BM transition
density, Chapman–Kolmogorov and `q ≥ 0`): for `x, y` near the vertex, the bridge density is
`≥ 0` a.e., integrable and of total mass `1` (area measure `r dr dθ`). Then
`∫_W |bridge density − excursion density| dz → 0` as `x, y → 0` in `W`. -/
theorem fva2b_tv_one (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t : ℝ) (ht : 0 < t)
    (htT : t < T)
    (hnn : ∀ᶠ xy in fva2b_vfilter ω, ∀ᵐ p ∂(fva2e_polar ω), 0 ≤ fva2b_bridge1 ω T t xy.1 xy.2 p)
    (hint : ∀ᶠ xy in fva2b_vfilter ω,
      Integrable (fun p : ℝ × ℝ => fva2b_bridge1 ω T t xy.1 xy.2 p * p.1) (fva2e_polar ω))
    (hone : ∀ᶠ xy in fva2b_vfilter ω,
      ∫ p, fva2b_bridge1 ω T t xy.1 xy.2 p * p.1 ∂(fva2e_polar ω) = 1) :
    Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => ∫ p, |fva2b_bridge1 ω T t xy.1 xy.2 p -
        fva2e_exc1 ω T t p.1 p.2| * p.1 ∂(fva2e_polar ω)) (fva2b_vfilter ω) (𝓝 0) := by
  have hae := fva2e_polar_ae ω
  have hS := fva2b_scheffe (μ := fva2e_polar ω) (l := fva2b_vfilter ω)
    (F := fun xy p => fva2b_bridge1 ω T t xy.1 xy.2 p * p.1)
    (f := fun p => fva2e_exc1 ω T t p.1 p.2 * p.1) hint
    (hnn.mono fun xy h => (h.and hae).mono fun p hp => mul_nonneg hp.1 (le_of_lt hp.2.1))
    (hone.mono fun xy h => by rw [h, fva2e_exc1_norm ω hω1 hω2 T t ht htT])
    (fva2b_exc1_integrable ω hω1 hω2 T t ht htT)
    (hae.mono fun p hp => by
      have h := fva2b_bridge_tendsto ω hω1 hω2 T (fun _ : Fin 1 => t) (fun _ => p) ht le_rfl htT
        ⟨hp.1, hp.2⟩ ⟨hp.1, hp.2⟩
      rw [fva2b_exc_one] at h
      exact h.mul_const p.1)
  refine hS.congr fun xy => integral_congr_ae (hae.mono fun p hp => ?_)
  simp only
  rw [← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < p.1 from hp.1)]

/-! ### Two interior times: joint normalization (Fubini) and total variation -/

/-- An a.e. limit (along a countably generated nontrivial filter) of eventually a.e.-nonnegative,
a.e.-strongly measurable functions is a.e.-strongly measurable and a.e. nonnegative. -/
lemma fva2b_lim_aesm_nonneg {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {F : ι → α → ℝ} {f : α → ℝ}
    (hF : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ ∧ ∀ᵐ a ∂μ, 0 ≤ F n a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) l (𝓝 (f a))) :
    AEStronglyMeasurable f μ ∧ ∀ᵐ a ∂μ, 0 ≤ f a := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto l
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hF)
  have hlim' : ∀ᵐ a ∂μ, Tendsto (fun n => F (u (n + N)) a) atTop (𝓝 (f a)) :=
    hlim.mono fun a ha => ha.comp ((hu.comp (tendsto_add_atTop_nat N)))
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hN (n + N) (by omega)).1) hlim', ?_⟩
  have hall : ∀ᵐ a ∂μ, ∀ n : ℕ, 0 ≤ F (u (n + N)) a :=
    ae_all_iff.2 fun n => (hN (n + N) (by omega)).2
  filter_upwards [hall, hlim'] with a h1 h2
  exact ge_of_tendsto' h2 h1

/-- Excursion density at two times `t₁ < t₂` in terms of the entrance law. -/
lemma fva2b_exc_two (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t₁ t₂ : ℝ) (z₁ z₂ : ℝ × ℝ) :
    fva2b_exc ω T ![t₁, t₂] ![z₁, z₂] = T ^ (1 + fva_lam ω) / fva_cw ω *
      fva2e_g ω t₁ z₁.1 z₁.2 * fva_qpol ω (t₂ - t₁) z₁.1 z₁.2 z₂.1 z₂.2 *
      fva2e_g ω (T - t₂) z₂.1 z₂.2 := by
  rw [fva2b_exc_eq_g ω hω1 hω2]
  simp [fva2b_mid]

instance fva2b_polar_sigmaFinite (ω : ℝ) : SigmaFinite (fva2e_polar ω) := by
  unfold fva2e_polar; infer_instance

/-- The polar product measure on pairs `w = (z₂, z₁)` (note the order: the outer Fubini variable
is the later point `z₂`). -/
abbrev fva2b_polar2 (ω : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (fva2e_polar ω).prod (fva2e_polar ω)

lemma fva2b_polar2_ae (ω : ℝ) : ∀ᵐ w ∂(fva2b_polar2 ω),
    w ∈ (Ioi (0:ℝ) ×ˢ Ioo 0 ω) ×ˢ (Ioi (0:ℝ) ×ˢ Ioo 0 ω) := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem
    ((measurableSet_Ioi.prod measurableSet_Ioo).prod (measurableSet_Ioi.prod measurableSet_Ioo))]
  filter_upwards [fva2e_polar_ae ω] with x hx
  filter_upwards [fva2e_polar_ae ω] with y hy
  exact ⟨hx, hy⟩

lemma fva2b_gg (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t r θ : ℝ) :
    T ^ (1 + fva_lam ω) / fva_cw ω * fva2e_g ω t r θ * fva2e_g ω (T - t) r θ =
      fva2e_exc1 ω T t r θ := by
  have h := fva2b_exc_eq_g ω hω1 hω2 T (fun _ : Fin 1 => t) (fun _ => (r, θ))
  rw [fva2b_exc_one] at h
  simp only [fva2b_mid, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  exact h.symm

/-- Two-time excursion density on `w = (z₂, z₁)`, times the area weights `r₁ r₂`. -/
def fva2b_exc2w (ω T t₁ t₂ : ℝ) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fva2b_exc ω T ![t₁, t₂] ![w.2, w.1] * (w.2.1 * w.1.1)

/-- Two-time bridge density on `w = (z₂, z₁)`, times the area weights `r₁ r₂`. -/
def fva2b_bridge2w (ω T t₁ t₂ : ℝ) (x y : ℝ × ℝ) (w : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  fva2b_bridge ω T x y ![t₁, t₂] ![w.2, w.1] * (w.2.1 * w.1.1)

lemma fva2b_exc2w_eq (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t₁ t₂ : ℝ)
    (z₂ z₁ : ℝ × ℝ) :
    fva2b_exc2w ω T t₁ t₂ (z₂, z₁) = T ^ (1 + fva_lam ω) / fva_cw ω *
      (fva2e_g ω t₁ z₁.1 z₁.2 * fva_qpol ω (t₂ - t₁) z₁.1 z₁.2 z₂.1 z₂.2 * z₁.1) *
      (fva2e_g ω (T - t₂) z₂.1 z₂.2 * z₂.1) := by
  unfold fva2b_exc2w
  rw [fva2b_exc_two ω hω1 hω2]
  ring

/-- Inner (`z₁`) integral of the two-time excursion density: the entrance law. -/
lemma fva2b_exc2w_inner (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t₁ t₂ : ℝ) (ht₁ : 0 < t₁)
    (h12 : t₁ < t₂) (z₂ : ℝ × ℝ) (hz : 0 ≤ z₂.1) :
    ∫ z₁, fva2b_exc2w ω T t₁ t₂ (z₂, z₁) ∂(fva2e_polar ω) = fva2e_exc1 ω T t₂ z₂.1 z₂.2 * z₂.1 := by
  simp_rw [fva2b_exc2w_eq ω hω1 hω2]
  rw [integral_mul_const, integral_const_mul,
    fva2e_entrance ω hω1 hω2 t₁ (t₂ - t₁) z₂.1 z₂.2 ht₁ (by linarith) hz,
    show t₁ + (t₂ - t₁) = t₂ by ring, ← fva2b_gg ω hω1 hω2]
  ring

lemma fva2b_exc2w_inner_integrable (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (h12 : t₁ < t₂) (z₂ : ℝ × ℝ) (hz : 0 ≤ z₂.1) :
    Integrable (fun z₁ => fva2b_exc2w ω T t₁ t₂ (z₂, z₁)) (fva2e_polar ω) := by
  simp_rw [fva2b_exc2w_eq ω hω1 hω2]
  exact ((fva2e_entrance_integrable ω hω1 hω2 t₁ (t₂ - t₁) z₂.1 z₂.2 ht₁ (by linarith)
    hz).const_mul _).mul_const _

/-- **Joint normalization for `j = 2`** (Fubini–Tonelli): if the two-time excursion density is
a.e. nonnegative and a.e.-strongly measurable on `W × W`, it is integrable with total mass `1`. -/
theorem fva2b_exc2_norm (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t₁ t₂ : ℝ) (ht₁ : 0 < t₁)
    (h12 : t₁ < t₂) (h2T : t₂ < T)
    (hm : AEStronglyMeasurable (fva2b_exc2w ω T t₁ t₂) (fva2b_polar2 ω))
    (h0 : ∀ᵐ w ∂(fva2b_polar2 ω), 0 ≤ fva2b_exc2w ω T t₁ t₂ w) :
    Integrable (fva2b_exc2w ω T t₁ t₂) (fva2b_polar2 ω) ∧
      ∫ w, fva2b_exc2w ω T t₁ t₂ w ∂(fva2b_polar2 ω) = 1 := by
  have hae := fva2e_polar_ae ω
  have hint : Integrable (fva2b_exc2w ω T t₁ t₂) (fva2b_polar2 ω) := by
    rw [integrable_prod_iff hm]
    refine ⟨hae.mono fun z₂ hz => fva2b_exc2w_inner_integrable ω hω1 hω2 T t₁ t₂ ht₁ h12 z₂
      (le_of_lt hz.1), ?_⟩
    refine (fva2b_exc1_integrable ω hω1 hω2 T t₂ (by linarith) h2T).congr ?_
    filter_upwards [hae, Measure.ae_ae_of_ae_prod h0] with z₂ hz h0'
    rw [← fva2b_exc2w_inner ω hω1 hω2 T t₁ t₂ ht₁ h12 z₂ (le_of_lt hz.1)]
    refine integral_congr_ae (h0'.mono fun z₁ h => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg h]
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  rw [integral_congr_ae (hae.mono fun z₂ hz =>
    fva2b_exc2w_inner ω hω1 hω2 T t₁ t₂ ht₁ h12 z₂ (le_of_lt hz.1))]
  exact fva2e_exc1_norm ω hω1 hω2 T t₂ (by linarith) h2T

/-- **Lemma `lem:bi-corner-bridge`, total-variation convergence, `j = 2`.** `fva2b_bridge2w`
and `fva2b_exc2w` are the densities w.r.t. `dr₂ dθ₂ dr₁ dθ₁` (area weights included), so the
integral below is the total-variation (`L¹`) distance on `W × W`.
Hypotheses as in `fva2b_tv_one` (classical; Chapman–Kolmogorov and `q ≥ 0`). The joint
normalization of the limit is *derived* (via `fva2b_lim_aesm_nonneg` and `fva2b_exc2_norm`). -/
theorem fva2b_tv_two (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T t₁ t₂ : ℝ) (ht₁ : 0 < t₁)
    (h12 : t₁ < t₂) (h2T : t₂ < T)
    (hnn : ∀ᶠ xy in fva2b_vfilter ω, ∀ᵐ w ∂(fva2b_polar2 ω), 0 ≤ fva2b_bridge2w ω T t₁ t₂ xy.1 xy.2 w)
    (hint : ∀ᶠ xy in fva2b_vfilter ω, Integrable (fva2b_bridge2w ω T t₁ t₂ xy.1 xy.2) (fva2b_polar2 ω))
    (hone : ∀ᶠ xy in fva2b_vfilter ω, ∫ w, fva2b_bridge2w ω T t₁ t₂ xy.1 xy.2 w ∂(fva2b_polar2 ω) = 1) :
    Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => ∫ w, |fva2b_bridge2w ω T t₁ t₂ xy.1 xy.2 w -
        fva2b_exc2w ω T t₁ t₂ w| ∂(fva2b_polar2 ω)) (fva2b_vfilter ω) (𝓝 0) := by
  obtain ⟨hω0, -, -, -⟩ := fva2e_lam_facts ω hω1 hω2
  have := fva2b_vfilter_neBot ω hω0
  have hlim : ∀ᵐ w ∂(fva2b_polar2 ω), Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      fva2b_bridge2w ω T t₁ t₂ xy.1 xy.2 w) (fva2b_vfilter ω) (𝓝 (fva2b_exc2w ω T t₁ t₂ w)) := by
    filter_upwards [fva2b_polar2_ae ω] with w hw
    have h := fva2b_bridge_tendsto ω hω1 hω2 T ![t₁, t₂] ![w.2, w.1] (by simpa using ht₁)
      (by simpa using h12.le) (by simpa using h2T) (by simpa using hw.2) (by simpa using hw.1)
    exact h.mul_const _
  obtain ⟨hm, h0⟩ := fva2b_lim_aesm_nonneg (l := fva2b_vfilter ω)
    ((hint.and hnn).mono fun xy h => ⟨h.1.aestronglyMeasurable, h.2⟩) hlim
  obtain ⟨hfi, hf1⟩ := fva2b_exc2_norm ω hω1 hω2 T t₁ t₂ ht₁ h12 h2T hm h0
  exact fva2b_scheffe hint hnn (hone.mono fun xy h => by rw [h, hf1]) hfi hlim

/-- **Lemma `lem:bi-corner-bridge`, total-variation convergence, general `j`** (on `W^{j+1}` with
the product polar measure and area weights `∏ rᵢ`). Besides the bridge hypotheses of
`fva2b_tv_one`, this takes the *joint* normalization of the limit (`hexc`) as a hypothesis: it is
proven here as an iterated integral for every `j` (`fva2b_exc_norm_iter`), and jointly for
`j = 2` (`fva2b_exc2_norm`); the Fubini identification for `j ≥ 3` is not formalized. -/
theorem fva2b_tv_gen (ω : ℝ) (hω1 : π / 2 < ω) (hω2 : ω < π) (T : ℝ) {j : ℕ}
    (τ : Fin (j + 1) → ℝ) (hτ0 : 0 < τ 0) (hτ : τ 0 ≤ τ (Fin.last j)) (hτT : τ (Fin.last j) < T)
    (hnn : ∀ᶠ xy in fva2b_vfilter ω, ∀ᵐ z ∂(Measure.pi fun _ => fva2e_polar ω),
      0 ≤ fva2b_bridge ω T xy.1 xy.2 τ z * ∏ i, (z i).1)
    (hint : ∀ᶠ xy in fva2b_vfilter ω, Integrable (fun z => fva2b_bridge ω T xy.1 xy.2 τ z *
      ∏ i, (z i).1) (Measure.pi fun _ => fva2e_polar ω))
    (hone : ∀ᶠ xy in fva2b_vfilter ω, ∫ z, fva2b_bridge ω T xy.1 xy.2 τ z * ∏ i, (z i).1
      ∂(Measure.pi fun _ => fva2e_polar ω) = 1)
    (hexci : Integrable (fun z => fva2b_exc ω T τ z * ∏ i, (z i).1)
      (Measure.pi fun _ => fva2e_polar ω))
    (hexc : ∫ z, fva2b_exc ω T τ z * ∏ i, (z i).1 ∂(Measure.pi fun _ => fva2e_polar ω) = 1) :
    Tendsto (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => ∫ z, |fva2b_bridge ω T xy.1 xy.2 τ z -
        fva2b_exc ω T τ z| * ∏ i, (z i).1 ∂(Measure.pi fun _ => fva2e_polar ω))
      (fva2b_vfilter ω) (𝓝 0) := by
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin (j + 1) => fva2e_polar ω),
      ∀ i, z i ∈ Ioi (0:ℝ) ×ˢ Ioo 0 ω := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually (fva2e_polar_ae ω)
  have hS := fva2b_scheffe hint hnn (hone.mono fun xy h => by rw [h, hexc]) hexci
    (hae.mono fun z hz => (fva2b_bridge_tendsto ω hω1 hω2 T τ z hτ0 hτ hτT (hz 0)
      (hz (Fin.last j))).mul_const _)
  refine hS.congr fun xy => integral_congr_ae (hae.mono fun z hz => ?_)
  have hp : 0 ≤ ∏ i, (z i).1 := Finset.prod_nonneg fun i _ => le_of_lt (hz i).1
  simp only
  rw [← sub_mul, abs_mul, abs_of_nonneg hp]

end FV

