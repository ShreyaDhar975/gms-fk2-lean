import FV.Open52B17

/-!
# FV §14–15 (`fvqb_CAT`), part 18: the discrete reduction holds eventually along the sequence

`fvqb_disc_ev`: from eq. `bulk-local-weight` (`fvf_bulk_local_weight`, as a hypothesis `hLW`),
for every `ε > 0`, eventually `|LHS_k - M_k| ≤ R_k + 3Cε` (`fvqb_discrete_bound` at `N = N_k`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.XA Sheffield

set_option maxHeartbeats 2000000 in
theorem fvqb_disc_ev {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {G : ℝ → ℝ × ℝ → ℝ} {t R b α ν : ℝ}
    (hLW : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (x : List Sym) (ℓ : ℕ), r < N →
      (∀ X ∈ fvf_cyl r x, fvf_ShieldHyp N t R b α ν r X) → mu p (fvf_cyl r x) ≠ 0 →
      (ℓ : ℝ) ≤ b⁻¹ * Real.sqrt N → N % 2 = (ℓ + 1) % 2 →
      |(N : ℝ) ^ (3 / 2 : ℝ) *
          ((mu p (fvf_A N ℓ t R b α ν ∩ fvf_cyl r x)).toReal / (mu p (fvf_cyl r x)).toReal) -
        fvf_K G α b (1 - r / N) (((fvf_c x : ℝ) - ℓ) / Real.sqrt N)| < ε)
    {M : ℝ}
    (hM : ∀ a ∈ Icc (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4),
      ∀ s ∈ Ioc 0 (2 * ((Real.sqrt α)⁻¹) ^ 2),
      ∀ v ∈ Icc (-(2 * (b + b⁻¹) * (Real.sqrt α)⁻¹)) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹),
        |G a (s, v)| ≤ M)
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0)
    (ht1 : 1 / 2 < t) (ht2 : t < 1) (hα : 0 < α) (hb : 0 < b)
    {Θ : Type} [TopologicalSpace Θ] {Φ : Θ → PathL → ℝ}
    (hΦ : Continuous (fun q : Θ × PathL => Φ q.1 q.2)) {C : ℝ} (hC : ∀ θ f, |Φ θ f| ≤ C)
    (hdep : ∀ θ (f f' : PathL), (∀ r ≤ t, f r = f' r) → Φ θ f = Φ θ f')
    {N : ℕ → ℕ} {x : ℕ → List Sym} {ℓ : ℕ → ℕ} {θ : ℕ → Θ} {y : ℝ}
    (hN : Tendsto N atTop atTop) (hx : ∀ k, (x k).length = fvq_j0 (N k) t)
    (hℓ : Tendsto (fun k => (ℓ k : ℝ) / Real.sqrt (N k)) atTop (𝓝 y)) (hy2 : y < b⁻¹)
    (hpar : ∀ k, N k % 2 = (ℓ k + 1) % 2) :
    ∀ ε > 0, ∀ᶠ k in atTop,
      |(N k : ℝ) ^ (3 / 2 : ℝ) *
          ((∫ X in fvf_A (N k) (ℓ k) t R b α ν ∩ fvf_cyl (fvq_j0 (N k) t) (x k),
              Φ (θ k) (fvq_win (1 - t) (fvq_bp (N k) X)) ∂(mu p)) /
            (mu p (fvf_cyl (fvq_j0 (N k) t) (x k))).toReal) -
        ∫ X', Φ (θ k) (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X'))) *
          fvqb_Khat G (N k) (ℓ k) t R b α ν (fvqb_cat (x k) X') ∂(mu p)| ≤
      (∫ X', fvqb_osc (Φ (θ k)) (((N k : ℝ) ^ ν + 1) / Real.sqrt (N k))
          (fvqb_wint t (fvqb_P2 (N k) t (fvqb_cat (x k) X'))) *
          fvqb_Khat G (N k) (ℓ k) t R b α ν (fvqb_cat (x k) X') ∂(mu p)) + 3 * C * ε := by
  intro ε hε
  have hℓev : ∀ᶠ k in atTop, 1 ≤ N k ∧ (ℓ k : ℝ) ≤ b⁻¹ * Real.sqrt (N k) := by
    filter_upwards [hℓ.eventually (gt_mem_nhds hy2), hN.eventually (eventually_ge_atTop 1)]
      with k hk hk1
    refine ⟨hk1, ?_⟩
    have hk0 : (0 : ℝ) < N k := by exact_mod_cast hk1
    rw [div_lt_iff₀ (Real.sqrt_pos.2 hk0)] at hk
    exact hk.le
  filter_upwards [hℓev, hN.eventually (hLW ε hε)] with k hk hLWk
  have hxm : (x k).length ≤ fvf_m (N k) t := by
    rw [hx k]; exact Nat.floor_mono (by
      have : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
      nlinarith)
  have hmN : fvf_m (N k) t + 1 ≤ N k := fvqb_floor_lt_N ht2 hk.1
  have hcyl := fvqb_cyl_ne_zero hp0 hp1 (x k)
  have key := fvqb_discrete_bound (p := p) (G := G) (R := R) (b := b) (ν := ν) (ℓ := ℓ k)
    ht1.le ht2.le hxm hmN hcyl (hΦ.comp (continuous_const.prodMk continuous_id)) (hC (θ k))
    (hdep (θ k)) (fun X => fvqb_Khat_bound hα hb hk.1 hk.2 hM hvan X) hε
    (fun r s hr hsh hc => hLWk r s (ℓ k) hr hsh hc hk.2 (hpar k))
  rw [hx k] at key
  exact key

end FV
