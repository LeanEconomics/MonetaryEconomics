/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NRMoneyInEquilibrium.MoneyDemand
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Distributional effects of monetary policy

Nosal and Rocheteau (2011), Chapter 6 "The Optimum Quantity of Money", Section 6.7,
pp. 150–153, equations (6.42)–(6.50).

Agents live for three subperiods (`r = 0`). A fraction `ρ ∈ (0, 1)` of newly born buyers is
productive and accumulates money in the CM; the others cannot. Productive buyers solve (6.43)
`max_z {−(γ − 1) z + σ [u(q(z)) − c(q(z))]}` with take-it-or-leave-it offers, so
`u'(q)/c'(q) = 1 + (γ − 1)/σ` (6.44) and `q = q*` at `γ = 1` (`foc_644`, `isMaxOn_643_iff`,
`isMaxOn_643_one`). Lump-sum transfers `τ` to all newborn buyers give (6.45)–(6.48)
(`transfer_645`, `m_647`, `tau_648`), so `τ < m` (`tau_lt_m`), and unproductive buyers consume
`q̃` with `c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)` (6.49) (`c_qUn_649`, `c_qUn_eq_of_prices`),
`q̃ < q` (`qUn_lt_qPr`). The dispersion `[c(q) − c(q̃)]/c(q) = 1/(1 + ρ(γ − 1))` is strictly
decreasing in `γ` (`dispersion_eq`, `dispersion_strictAntiOn`).

Welfare (6.50) `W = σ ρ [u(q) − c(q)] + σ (1 − ρ)[u(q̃) − c(q̃)]`. The book differentiates
`q̃` and `W` at `γ = 1⁺` and divides by `c'(0)`, which is `0` under its own assumption
`c'(0) = 0` (printed error): under `DMPrefs.BookCost` the right difference quotient of `q̃`
tends to `+∞` (`tendsto_qUn_quot`), so `q̃` has no finite right derivative at `1`
(`not_hasDerivWithinAt_qUn`); for `c(q) = q²/2` (power family, `b = 1`) the printed value
`ρ c(q*)/c'(0)` is a division by zero (`printed_dqtilde_false`). The corrected statement, which
needs no cost assumption beyond `DMPrefs`: the right difference quotient of welfare tends to
`+∞` (`tendsto_welfare_quot`), so welfare is strictly higher than at price stability for all
`γ` slightly above `1` (`welfare_rises`), and `W` has no finite right derivative at `1`
(`not_hasDerivWithinAt_welfare`). The proof: the productive buyers' loss is at most
`ρ (γ − 1)[c(q*) − c(q(γ))] = o(γ − 1)` by their own optimality (`productive_loss`), while the
unproductive buyers' gain is `[u(q̃) − c(q̃)]` with `c(q̃) ∼ ρ (γ − 1) c(q*)` and `u/c → ∞` at `0`.
Instances: `u = 2√q`, `c = q` (`sqrtLinear_welfare_rises`).
-/

namespace NosalRocheteau.OptimumQuantity.Distribution

open Filter Topology NosalRocheteau.Environment NosalRocheteau.Environment.Prefs
open NosalRocheteau.MoneyInEquilibrium.Protocol NosalRocheteau.MoneyInEquilibrium.TakeItOrLeaveIt
open NosalRocheteau.MoneyInEquilibrium.MoneyDemand

/-! ## (6.42)–(6.44): productive buyers -/

/-- Nosal and Rocheteau (2011), p. 151, (6.42) ⇒ (6.43): with `φ_t = γ φ_{t+1}` and
`z = φ_{t+1} m`, the productive buyer's objective `−φ_t m + σ S(φ_{t+1} m) + φ_{t+1} m` equals
`−(γ − 1) z + σ S(z)`. -/
theorem obj_642_eq_643 (S : ℝ → ℝ) {φt φt1 γ σ m : ℝ} (hφ : φt = γ * φt1) :
    -φt * m + σ * S (φt1 * m) + φt1 * m = demandObj S σ (γ - 1) (φt1 * m) := by
  unfold demandObj
  rw [hφ]
  ring

open Classical in
/-- Nosal and Rocheteau (2011), p. 152: the DM consumption of productive buyers, `q*` at
`γ = 1` and the solution `q(γ − 1)` of (6.44) for `γ > 1`. -/
noncomputable def qPr (P : DMPrefs) (σ γ : ℝ) : ℝ := if γ = 1 then P.qstar else qD P σ (γ - 1)

/-- Nosal and Rocheteau (2011), p. 152, (6.48)–(6.49): the factor `ρ(γ − 1)/(1 + ρ(γ − 1))`. -/
noncomputable def kappa (ρ γ : ℝ) : ℝ := ρ * (γ - 1) / (1 + ρ * (γ - 1))

/-- Nosal and Rocheteau (2011), p. 153, (6.49): the DM consumption of unproductive buyers,
`c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)`. -/
noncomputable def qUn (P : DMPrefs) (σ ρ γ : ℝ) : ℝ := P.cinv (kappa ρ γ * P.c (qPr P σ γ))

/-- Nosal and Rocheteau (2011), p. 153, (6.50): social welfare
`W = σ ρ [u(q) − c(q)] + σ (1 − ρ)[u(q̃) − c(q̃)]`. -/
noncomputable def welfare (P : DMPrefs) (σ ρ γ : ℝ) : ℝ :=
  σ * ρ * P.surplus (qPr P σ γ) + σ * (1 - ρ) * P.surplus (qUn P σ ρ γ)

variable {P : DMPrefs} {σ ρ γ : ℝ}

/-- Nosal and Rocheteau (2011), p. 152: at a constant money supply productive buyers consume
`q*`. -/
theorem qPr_one : qPr P σ 1 = P.qstar := by simp [qPr]

/-- Nosal and Rocheteau (2011), p. 152: for `γ > 1`, `q = q(γ − 1)`. -/
theorem qPr_of_gt (hγ : 1 < γ) : qPr P σ γ = qD P σ (γ - 1) := by
  simp [qPr, hγ.ne']

/-- Nosal and Rocheteau (2011), p. 152, (6.44): for `γ > 1`,
`u'(q)/c'(q) = 1 + (γ − 1)/σ`. -/
theorem foc_644 (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) :
    ratio P (qPr P σ γ) = 1 + (γ - 1) / σ := by
  rw [qPr_of_gt hγ]
  exact ratio_qD hS hσ (by linarith)

/-- Nosal and Rocheteau (2011), p. 152, (6.43): for `γ > 1` the productive buyer's choice is
unique, `z = c(q)` with `q` from (6.44). -/
theorem isMaxOn_643_iff (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) {z : ℝ} (hz : 0 ≤ z) :
    IsMaxOn (demandObj (tS P) σ (γ - 1)) (Set.Ici 0) z ↔ z = P.c (qPr P σ γ) := by
  rw [qPr_of_gt hγ]
  exact tioli_isMaxOn_iff hS hσ (by linarith) hz

/-- Nosal and Rocheteau (2011), p. 152: at `γ = 1` every solution of (6.43) buys `q*`. -/
theorem isMaxOn_643_one (hσ : 0 < σ) {z : ℝ} (hz : 0 ≤ z)
    (h : IsMaxOn (demandObj (tS P) σ (1 - 1)) (Set.Ici 0) z) : tq P z = P.qstar := by
  rw [sub_self, tioli_isMaxOn_zero_iff hσ hz] at h
  exact tq_of_le h

/-- Nosal and Rocheteau (2011), p. 153: for `γ > 1`, `q ∈ (0, q*)`. -/
theorem qPr_mem (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) :
    qPr P σ γ ∈ Set.Ioo 0 P.qstar := by
  rw [qPr_of_gt hγ]
  exact (qD_mem hS hσ (by linarith)).1

/-- Nosal and Rocheteau (2011), p. 153: `q` decreases as `γ` increases (inflation tax). -/
theorem qPr_strictAntiOn (hS : P.Smooth) (hσ : 0 < σ) : StrictAntiOn (qPr P σ) (Set.Ioi 1) := by
  intro x (hx : 1 < x) y (hy : 1 < y) hxy
  rw [qPr_of_gt hx, qPr_of_gt hy]
  exact qD_strictAntiOn hS hσ (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
    (by linarith)

/-- Nosal and Rocheteau (2011), p. 152: `0 ≤ q ≤ q*` for every `γ ≥ 1`. -/
theorem qPr_mem_Icc (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 ≤ γ) :
    qPr P σ γ ∈ Set.Icc 0 P.qstar := by
  rcases hγ.lt_or_eq with h | h
  · exact ⟨(qPr_mem hS hσ h).1.le, (qPr_mem hS hσ h).2.le⟩
  · rw [← h, qPr_one]
    exact ⟨P.qstar_pos.le, le_rfl⟩

/-! ## (6.45)–(6.49): transfers and the distribution of money -/

/-- Nosal and Rocheteau (2011), p. 152, (6.45): with `M_t = γ M_{t−1}`, the transfer is
`τ = M_t − M_{t−1} = (γ − 1)/γ · M_t`. -/
theorem transfer_645 {Mt Mt1 : ℝ} (hM : Mt = γ * Mt1) (hγ : γ ≠ 0) :
    Mt - Mt1 = (γ - 1) / γ * Mt := by
  rw [hM]
  field_simp

/-- Nosal and Rocheteau (2011), p. 152, (6.46)–(6.47): money-market clearing
`ρ m + (1 − ρ) τ = M` with (6.45) gives `m = (M/ρ)(1 + ρ(γ − 1))/γ`. -/
theorem m_647 {m τ M : ℝ} (h46 : ρ * m + (1 - ρ) * τ = M) (h45 : τ = (γ - 1) / γ * M)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) : m = M / ρ * ((1 + ρ * (γ - 1)) / γ) := by
  subst h45
  field_simp
  field_simp at h46
  linear_combination h46

/-- Nosal and Rocheteau (2011), p. 152, (6.48): `τ = ρ(γ − 1)/(1 + ρ(γ − 1)) · m`. -/
theorem tau_648 {m τ M : ℝ} (h46 : ρ * m + (1 - ρ) * τ = M) (h45 : τ = (γ - 1) / γ * M)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 0) (h1 : 1 + ρ * (γ - 1) ≠ 0) : τ = kappa ρ γ * m := by
  have h1' : 1 + (γ - 1) * ρ ≠ 0 := by rwa [mul_comm]
  rw [m_647 h46 h45 hρ hγ, h45, kappa]
  field_simp

/-- Nosal and Rocheteau (2011), p. 152: for `ρ > 0` and `γ ≥ 1`,
`0 ≤ ρ(γ − 1)/(1 + ρ(γ − 1)) < 1`. -/
theorem kappa_mem (hρ : 0 < ρ) (hγ : 1 ≤ γ) : 0 ≤ kappa ρ γ ∧ kappa ρ γ < 1 := by
  have h0 : 0 ≤ ρ * (γ - 1) := mul_nonneg hρ.le (by linarith)
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [kappa, div_lt_one (by linarith)]
  linarith

/-- Nosal and Rocheteau (2011), p. 152, (6.48): `τ < m`: unproductive buyers are poorer than
productive ones. -/
theorem tau_lt_m {m τ : ℝ} (hρ : 0 < ρ) (hγ : 1 ≤ γ) (hm : 0 < m) (h48 : τ = kappa ρ γ * m) :
    τ < m := by
  rw [h48]
  have := (kappa_mem hρ hγ).2
  nlinarith

/-- Nosal and Rocheteau (2011), p. 153, (6.49): with buyer-takes-all bargaining
`c(q) = φ m` and `c(q̃) = φ τ`, so (6.48) gives `c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)`. -/
theorem c_qUn_eq_of_prices {q qt φ m τ : ℝ} (hq : P.c q = φ * m) (hqt : P.c qt = φ * τ)
    (h48 : τ = kappa ρ γ * m) : P.c qt = kappa ρ γ * P.c q := by
  rw [hqt, hq, h48]
  ring

/-- Nosal and Rocheteau (2011), p. 153, (6.49): `c(q̃) = ρ(γ − 1)/(1 + ρ(γ − 1)) c(q)`. -/
theorem c_qUn_649 (hρ : 0 < ρ) (hγ : 1 ≤ γ) :
    P.c (qUn P σ ρ γ) = kappa ρ γ * P.c (qPr P σ γ) := by
  unfold qUn
  rcases hγ.lt_or_eq with h | h
  · exact P.c_cinv (mul_nonneg (kappa_mem hρ hγ).1 (P.c_nonneg (by
      unfold qPr; simp only [h.ne', ↓reduceIte]; exact P.cinv_nonneg _)))
  · rw [← h, qPr_one]
    exact P.c_cinv (mul_nonneg (kappa_mem hρ le_rfl).1 (P.c_nonneg P.qstar_pos.le))

/-- Nosal and Rocheteau (2011), p. 153: unproductive buyers spend all their balances
`c(q̃) < c(q) ≤ c(q*)`: their take-it-or-leave-it quantity is `q̃`. -/
theorem tq_unproductive (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hγ : 1 ≤ γ) :
    tq P (kappa ρ γ * P.c (qPr P σ γ)) = qUn P σ ρ γ := by
  have hq := qPr_mem_Icc hS hσ hγ
  have hk := kappa_mem hρ hγ
  have hc : P.c (qPr P σ γ) ≤ P.c P.qstar :=
    P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hq.1) (Set.mem_Ici.mpr P.qstar_pos.le) hq.2
  have hcs := P.c_pos P.qstar_pos
  have h0 := P.c_nonneg hq.1
  apply tq_of_lt
  nlinarith

/-- Nosal and Rocheteau (2011), p. 153: `q̃ < q` for every `γ ≥ 1`. -/
theorem qUn_lt_qPr (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hγ : 1 ≤ γ) :
    qUn P σ ρ γ < qPr P σ γ := by
  have hq := qPr_mem_Icc hS hσ hγ
  have hqpos : 0 < qPr P σ γ := by
    rcases hγ.lt_or_eq with h | h
    · exact (qPr_mem hS hσ h).1
    · rw [← h, qPr_one]; exact P.qstar_pos
  have hc := c_qUn_649 (P := P) (σ := σ) hρ hγ
  have hk := kappa_mem hρ hγ
  have hcp := P.c_pos hqpos
  have hlt : P.c (qUn P σ ρ γ) < P.c (qPr P σ γ) := by rw [hc]; nlinarith
  by_contra hle
  push Not at hle
  have := P.c_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hqpos.le)
    (Set.mem_Ici.mpr (hqpos.le.trans hle)) hle
  linarith

/-- Nosal and Rocheteau (2011), p. 153: the dispersion of real balances
`[c(q) − c(q̃)]/c(q) = 1/(1 + ρ(γ − 1))`. -/
theorem dispersion_eq {cq cqt : ℝ} (hc : cq ≠ 0) (h49 : cqt = kappa ρ γ * cq)
    (h1 : 1 + ρ * (γ - 1) ≠ 0) : (cq - cqt) / cq = 1 / (1 + ρ * (γ - 1)) := by
  rw [h49, kappa]
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 153: the dispersion `1/(1 + ρ(γ − 1))` strictly decreases as
`γ ≥ 1` increases. -/
theorem dispersion_strictAntiOn (hρ : 0 < ρ) :
    StrictAntiOn (fun γ : ℝ => 1 / (1 + ρ * (γ - 1))) (Set.Ici 1) := by
  intro x (hx : 1 ≤ x) y (hy : 1 ≤ y) hxy
  have h1 : 0 < 1 + ρ * (x - 1) := by nlinarith
  apply one_div_lt_one_div_of_lt h1
  nlinarith

/-! ## (6.50): welfare near price stability -/

/-- Nosal and Rocheteau (2011), p. 153: at price stability unproductive buyers do not consume. -/
theorem qUn_one : qUn P σ ρ 1 = 0 := by
  simp [qUn, kappa, P.cinv_zero]

/-- Nosal and Rocheteau (2011), p. 153: welfare at price stability, `W(1) = σ ρ [u(q*) − c(q*)]`. -/
theorem welfare_one : welfare P σ ρ 1 = σ * ρ * P.surplus P.qstar := by
  simp [welfare, qPr_one, qUn_one, P.surplus_zero]

/-- Nosal and Rocheteau (2011), p. 153: the productive buyers' loss is second order: by their
optimality in (6.43), `σ [S(q*) − S(q)] ≤ (γ − 1)[c(q*) − c(q)]`. -/
theorem productive_loss (hS : P.Smooth) (hσ : 0 < σ) (hγ : 1 < γ) :
    σ * (P.surplus P.qstar - P.surplus (qPr P σ γ)) ≤
      (γ - 1) * (P.c P.qstar - P.c (qPr P σ γ)) := by
  have hi : 0 < γ - 1 := by linarith
  obtain ⟨_, hmax⟩ := zD_spec (σ := σ) (tS_demandShape (P := P)) hi
  have hm := zD_mem (σ := σ) tS_demandShape (tS_demandSmooth hS) hσ hi
  have h := hmax (Set.mem_Ici.mpr (zbar_pos P).le)
  simp only [Set.mem_ofPred_eq, demandObj] at h
  rw [tS_of_le le_rfl, tS_eq_surplus, tq_of_lt hm.2] at h
  rw [qPr_of_gt hγ, (qD_mem hS hσ hi).2]
  have : qD P σ (γ - 1) = P.cinv (zD (tS P) σ (γ - 1)) := rfl
  rw [this]
  linarith

/-- Nosal and Rocheteau (2011), p. 153: `γ ↦ γ − 1` maps `γ → 1⁺` to `i → 0⁺`. -/
theorem tendsto_sub_one : Tendsto (fun γ : ℝ => γ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    exact sub_pos.mpr hγ

/-- Nosal and Rocheteau (2011), p. 153: `c(q(γ)) → c(q*)` as `γ → 1⁺`. -/
theorem tendsto_c_qPr (hS : P.Smooth) (hσ : 0 < σ) :
    Tendsto (fun γ => P.c (qPr P σ γ)) (𝓝[>] 1) (𝓝 (P.c P.qstar)) := by
  have h := (tendsto_zD (σ := σ) tS_demandShape (tS_demandSmooth hS) tS_strictMonoOn hσ).comp
    (tendsto_sub_one)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
  simp only [Function.comp]
  rw [qPr_of_gt hγ, (qD_mem hS hσ (by linarith)).2]

/-- Nosal and Rocheteau (2011), p. 153: `c(q̃)/(γ − 1) → ρ c(q*)` as `γ → 1⁺`. -/
theorem tendsto_y_quot (hS : P.Smooth) (hσ : 0 < σ) :
    Tendsto (fun γ => kappa ρ γ * P.c (qPr P σ γ) / (γ - 1)) (𝓝[>] 1)
      (𝓝 (ρ * P.c P.qstar)) := by
  have hden : Tendsto (fun γ : ℝ => 1 + ρ * (γ - 1)) (𝓝[>] 1) (𝓝 (1 + ρ * (1 - 1))) :=
    ((continuous_const.add (continuous_const.mul (continuous_sub_right 1))).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := ρ)).mul (tendsto_c_qPr hS hσ) |>.div hden (by simp)
  simp only [sub_self, mul_zero, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
  have h1 : γ - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply]
  rw [kappa]
  field_simp

/-- Nosal and Rocheteau (2011), p. 153: `c(q̃) → 0⁺` as `γ → 1⁺`. -/
theorem tendsto_y (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (fun γ => kappa ρ γ * P.c (qPr P σ γ)) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (tendsto_y_quot (ρ := ρ) hS hσ).mul
      ((continuous_sub_right (1 : ℝ)).tendsto 1 |>.mono_left nhdsWithin_le_nhds)
    simp only [sub_self, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    have h1 : γ - 1 ≠ 0 := by linarith
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    have hk : 0 < kappa ρ γ := div_pos (mul_pos hρ (by linarith)) (by nlinarith)
    exact mul_pos hk (P.c_pos (qPr_mem hS hσ hγ).1)

/-- Nosal and Rocheteau (2011), p. 153: the unproductive buyers' gain is first order and more:
`[u(q̃) − c(q̃)]/(γ − 1) → +∞` as `γ → 1⁺` (`u/c → ∞` at `0`). -/
theorem tendsto_unproductive_quot (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (fun γ => P.surplus (qUn P σ ρ γ) / (γ - 1)) (𝓝[>] 1) atTop := by
  have hy := tendsto_y (P := P) hS hσ hρ
  have hratio : Tendsto (fun γ => P.u (qUn P σ ρ γ) / (kappa ρ γ * P.c (qPr P σ γ)) + -1)
      (𝓝[>] 1) atTop :=
    (P.tendsto_u_cinv_div.comp hy).atTop_add tendsto_const_nhds
  have hprod := hratio.atTop_mul_pos (mul_pos hρ (P.c_pos P.qstar_pos)) (tendsto_y_quot hS hσ)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hy self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    (hy0 : 0 < kappa ρ γ * P.c (qPr P σ γ))
  have h1 : γ - 1 ≠ 0 := by linarith
  have hcU : P.c (qUn P σ ρ γ) = kappa ρ γ * P.c (qPr P σ γ) := c_qUn_649 hρ hγ.le
  rw [DMPrefs.surplus, hcU]
  set y := kappa ρ γ * P.c (qPr P σ γ)
  field_simp
  ring

/-- Nosal and Rocheteau (2011), p. 153, corrected: the right difference quotient of welfare
(6.50) at price stability tends to `+∞`, `[W(γ) − W(1)]/(γ − 1) → +∞` as `γ → 1⁺`. -/
theorem tendsto_welfare_quot (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun γ => (welfare P σ ρ γ - welfare P σ ρ 1) / (γ - 1)) (𝓝[>] 1) atTop := by
  have hlow : Tendsto (fun γ => σ * (1 - ρ) * (P.surplus (qUn P σ ρ γ) / (γ - 1)) +
      -ρ * (P.c P.qstar - P.c (qPr P σ γ))) (𝓝[>] 1) atTop := by
    refine ((tendsto_unproductive_quot hS hσ hρ).const_mul_atTop
      (mul_pos hσ (by linarith))).atTop_add (C := -ρ * (P.c P.qstar - P.c P.qstar)) ?_
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_c_qPr hS hσ))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 1 < γ)
  have h1 : 0 < γ - 1 := by linarith
  have hl := productive_loss hS hσ hγ
  rw [welfare_one, welfare]
  rw [le_div_iff₀ h1]
  have e : σ * (1 - ρ) * (P.surplus (qUn P σ ρ γ) / (γ - 1)) * (γ - 1) =
      σ * (1 - ρ) * P.surplus (qUn P σ ρ γ) := by field_simp
  have hl' : ρ * (σ * (P.surplus P.qstar - P.surplus (qPr P σ γ))) ≤
      ρ * ((γ - 1) * (P.c P.qstar - P.c (qPr P σ γ))) := mul_le_mul_of_nonneg_left hl hρ.le
  nlinarith [e]

/-- Nosal and Rocheteau (2011), p. 153, corrected: welfare is strictly higher than at price
stability for every `γ` slightly above `1`. -/
theorem welfare_rises (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ γ in 𝓝[>] 1, welfare P σ ρ 1 < welfare P σ ρ γ := by
  filter_upwards [(tendsto_welfare_quot hS hσ hρ hρ1).eventually_gt_atTop 0,
    self_mem_nhdsWithin] with γ h (hγ : 1 < γ)
  have := (div_pos_iff_of_pos_right (sub_pos.mpr hγ)).mp h
  linarith

/-- Nosal and Rocheteau (2011), p. 153: a function whose right difference quotient at `x` tends
to `+∞` has no finite right derivative at `x`. -/
theorem not_hasDerivWithinAt_of_quot {f : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[>] x) atTop) (d : ℝ) :
    ¬ HasDerivWithinAt f d (Set.Ioi x) x := by
  intro hd
  rw [hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi x) (by simp)] at hd
  have hs : slope f x = fun y => (f y - f x) / (y - x) := by
    funext y
    rw [slope_def_field]
  rw [hs] at hd
  exact not_tendsto_nhds_of_tendsto_atTop h d hd

/-- Nosal and Rocheteau (2011), p. 153, printed error: `dW/dγ|_{γ=1⁺}` is not a real number;
welfare has no finite right derivative at price stability, whatever value `d` (such as the
printed `σ(1 − ρ)[u'(0)/c'(0) − 1] ρ c(q*)`) is proposed. -/
theorem not_hasDerivWithinAt_welfare (hS : P.Smooth) (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (d : ℝ) : ¬ HasDerivWithinAt (welfare P σ ρ) d (Set.Ioi 1) 1 :=
  not_hasDerivWithinAt_of_quot (tendsto_welfare_quot hS hσ hρ hρ1) d

/-- Nosal and Rocheteau (2011), p. 153: under the book's cost assumptions (`DMPrefs.BookCost`,
`c(q)/q → 0 = c'(0)`) the right difference quotient of `q̃` tends to `+∞`. -/
theorem tendsto_qUn_quot (hS : P.Smooth) (hB : P.BookCost) (hσ : 0 < σ) (hρ : 0 < ρ) :
    Tendsto (fun γ => (qUn P σ ρ γ - qUn P σ ρ 1) / (γ - 1)) (𝓝[>] 1) atTop := by
  have hy := tendsto_y (P := P) hS hσ hρ
  -- `c(q)/q → 0⁺`, hence `q/c(q) → ∞`, hence `c⁻¹(y)/y → ∞`
  have hslope : Tendsto (fun q => P.c q / q) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hB.c_slope_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact div_pos (P.c_pos hq) hq
  have hinv : Tendsto (fun y => P.cinv y / y) (𝓝[>] 0) atTop := by
    have h := (hslope.comp P.tendsto_cinv_nhdsGT).inv_tendsto_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp only [Pi.inv_apply, Function.comp, P.c_cinv hy.le, inv_div]
  have hprod := (hinv.comp hy).atTop_mul_pos (mul_pos hρ (P.c_pos P.qstar_pos))
    (tendsto_y_quot hS hσ)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hy self_mem_nhdsWithin] with γ (hγ : 1 < γ)
    (hy0 : 0 < kappa ρ γ * P.c (qPr P σ γ))
  have h1 : γ - 1 ≠ 0 := by linarith
  simp only [Function.comp, qUn_one, sub_zero]
  unfold qUn
  set y := kappa ρ γ * P.c (qPr P σ γ)
  field_simp

/-- Nosal and Rocheteau (2011), p. 153, printed error: under `c'(0) = 0` (`DMPrefs.BookCost`)
`q̃` has no finite right derivative at `γ = 1`; the printed `dq̃/dγ = ρ c(q*)/c'(0)` divides by
zero. -/
theorem not_hasDerivWithinAt_qUn (hS : P.Smooth) (hB : P.BookCost) (hσ : 0 < σ) (hρ : 0 < ρ)
    (d : ℝ) : ¬ HasDerivWithinAt (qUn P σ ρ) d (Set.Ioi 1) 1 :=
  not_hasDerivWithinAt_of_quot (tendsto_qUn_quot hS hB hσ hρ) d

/-! ## Instances -/

/-- Nosal and Rocheteau (2011), p. 153: for the power cost `c(q) = q^(1+b)/(1+b)` with `b > 0`,
`c'(0) = 0`. -/
theorem powerPrefs_deriv_c_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    deriv (Examples.powerPrefs a b ha0 ha1 hb.le).c 0 = 0 := by
  have h := (Real.hasDerivAt_rpow_const (x := 0) (p := 1 + b) (Or.inr (by linarith))).const_mul
    (1 + b)⁻¹
  have e : (Examples.powerPrefs a b ha0 ha1 hb.le).c = fun q => (1 + b)⁻¹ * q ^ (1 + b) := rfl
  rw [e, h.deriv, add_sub_cancel_left, Real.zero_rpow hb.ne', mul_zero, mul_zero]

/-- Nosal and Rocheteau (2011), p. 153, printed error: for `u = q^(1−a)/(1−a)`,
`c = q^(1+b)/(1+b)` with `b > 0` (e.g. `c = q²/2`), the printed derivative
`dq̃/dγ = ρ c(q*)/c'(0)` is false: `c'(0) = 0`, and `q̃` has no finite right derivative. -/
theorem printed_dqtilde_false {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hσ : 0 < σ)
    (hρ : 0 < ρ) :
    deriv (Examples.powerPrefs a b ha0 ha1 hb.le).c 0 = 0 ∧
      ¬ HasDerivWithinAt (qUn (Examples.powerPrefs a b ha0 ha1 hb.le) σ ρ)
        (ρ * (Examples.powerPrefs a b ha0 ha1 hb.le).c
          (Examples.powerPrefs a b ha0 ha1 hb.le).qstar /
          deriv (Examples.powerPrefs a b ha0 ha1 hb.le).c 0) (Set.Ioi 1) 1 :=
  ⟨powerPrefs_deriv_c_zero ha0 ha1 hb,
    not_hasDerivWithinAt_qUn (Examples.powerPrefs_smooth a b ha0 ha1 hb.le)
      (Examples.powerPrefs_bookCost a b ha0 ha1 hb) hσ hρ _⟩

/-- Nosal and Rocheteau (2011), p. 153: for `u = 2√q`, `c = q`, welfare rises for `γ` slightly
above `1`. -/
theorem sqrtLinear_welfare_rises (hσ : 0 < σ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ γ in 𝓝[>] 1, welfare Examples.sqrtLinear σ ρ 1 < welfare Examples.sqrtLinear σ ρ γ :=
  welfare_rises Examples.sqrtLinear_smooth hσ hρ hρ1

end NosalRocheteau.OptimumQuantity.Distribution
