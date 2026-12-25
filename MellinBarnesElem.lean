import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Mellin–Barnes の節（Legendre の素数和）の、初等的な部分だけの形式化

ここにあるのは証明の中で使う **初等的な不等式と恒等式だけ**。
補題（区分評価、Mellin 変換の減衰）と定理（演算回数）そのものは形式化していない。

* `cosh_eta`：t > 1 で cosh(log((t+1)/(t−1))) ＝ (t²+1)/(t²−1)。
* `factor_identity`：x < 1、t > 1、a ＝ (1+x)/(1−x) で
  (t²+1)/(t²−1) − x ＝ (1−x)·(1 + a/t²)/(1 − 1/t²)。（積表示 F ＝ Σ log(1+a_j/t²) − n·log(1−1/t²) の一因子。）
* `geom_tail`：0 ≤ ρ < 1 で Σ_{k<N} ρ^(K+k) ≤ ρ^K/(1−ρ)。（遠方の級数の打ち切り。）
* `abs_log_one_add_le`：|δ| ≤ 1/2 なら |log(1+δ)| ≤ 2|δ|。（相対誤差から log の誤差へ。）
* `gevrey_choice`：(B·M)²·e² ≤ τ なら (B·M)^(2M) ≤ τ^M·e^(−2M)。（部分積分の回数 M ≈ √τ/(eB) の選び方。）
* `far_coeff_bound`：0 ≤ a_j ≤ A、Σ a_j ＝ n² なら Σ a_j^(k+1) ≤ A^k·n²。（遠方の級数の係数の評価。）
-/

namespace MellinBarnes

open Real

theorem cosh_eta (t : ℝ) (ht : 1 < t) :
    Real.cosh (Real.log ((t + 1) / (t - 1))) = (t ^ 2 + 1) / (t ^ 2 - 1) := by
  have h1 : 0 < t - 1 := by linarith
  have h2 : 0 < t + 1 := by linarith
  have h3 : 0 < t ^ 2 - 1 := by nlinarith
  rw [Real.cosh_log (div_pos h2 h1)]
  field_simp
  ring

theorem factor_identity (t x : ℝ) (ht : 1 < t) (hx : x < 1) :
    (t ^ 2 + 1) / (t ^ 2 - 1) - x
      = (1 - x) * (1 + ((1 + x) / (1 - x)) / t ^ 2) / (1 - 1 / t ^ 2) := by
  have h0 : 0 < t := by linarith
  have h3 : t ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : 1 - x ≠ 0 := by linarith
  have h5 : t ^ 2 ≠ 0 := by positivity
  have h6 : 1 - 1 / t ^ 2 ≠ 0 := by
    have : 1 - 1 / t ^ 2 = (t ^ 2 - 1) / t ^ 2 := by field_simp
    rw [this]; exact div_ne_zero h3 h5
  field_simp
  ring

theorem geom_tail (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (K N : ℕ) :
    ∑ k ∈ Finset.range N, ρ ^ (K + k) ≤ ρ ^ K / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := by linarith
  have e : ∑ k ∈ Finset.range N, ρ ^ (K + k) = ρ ^ K * ∑ k ∈ Finset.range N, ρ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => pow_add ρ K k)
  have hs : (∑ k ∈ Finset.range N, ρ ^ k) * (1 - ρ) = 1 - ρ ^ N := by
    have := geom_sum_mul ρ N
    linarith [this]
  have hle : ∑ k ∈ Finset.range N, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ hpos, hs]
    linarith [pow_nonneg h0 N]
  rw [e, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg h0 K)

theorem abs_log_one_add_le (δ : ℝ) (h : |δ| ≤ 1 / 2) : |Real.log (1 + δ)| ≤ 2 * |δ| := by
  have hb := abs_le.mp h
  have hpos : 0 < 1 + δ := by linarith [hb.1]
  have hup : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlo : 1 - (1 + δ)⁻¹ ≤ Real.log (1 + δ) := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
  rw [hinv] at hlo
  have hlo2 : -(2 * |δ|) ≤ δ / (1 + δ) := by
    rw [le_div_iff₀ hpos]
    rcases le_or_gt 0 δ with hd | hd
    · rw [abs_of_nonneg hd]; nlinarith
    · rw [abs_of_neg hd]; nlinarith [hb.1]
  rw [abs_le]
  exact ⟨le_trans hlo2 hlo, le_trans hup (by linarith [le_abs_self δ, abs_nonneg δ])⟩

theorem gevrey_choice (B τ : ℝ) (M : ℕ) (hB : 0 ≤ B)
    (h : (B * M) ^ 2 * Real.exp 2 ≤ τ) :
    (B * M) ^ (2 * M) ≤ τ ^ M * Real.exp (-(2 * (M : ℝ))) := by
  have he : 0 < Real.exp 2 := Real.exp_pos 2
  have h1 : (B * M) ^ 2 ≤ τ * Real.exp (-2) := by
    have : τ * Real.exp (-2) = τ / Real.exp 2 := by rw [Real.exp_neg]; ring
    rw [this, le_div_iff₀ he]; exact h
  have h2 : ((B * M) ^ 2) ^ M ≤ (τ * Real.exp (-2)) ^ M :=
    pow_le_pow_left₀ (by positivity) h1 M
  have e1 : (B * M) ^ (2 * M) = ((B * M) ^ 2) ^ M := pow_mul _ _ _
  have e2 : (τ * Real.exp (-2)) ^ M = τ ^ M * Real.exp (-(2 * (M : ℝ))) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [e1, ← e2]; exact h2

theorem far_coeff_bound {ι : Type*} (s : Finset ι) (a : ι → ℝ) (A N : ℝ) (k : ℕ)
    (h0 : ∀ j ∈ s, 0 ≤ a j) (hA : ∀ j ∈ s, a j ≤ A) (hsum : ∑ j ∈ s, a j = N) :
    ∑ j ∈ s, a j ^ (k + 1) ≤ A ^ k * N := by
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 j hj) (hA j hj) k) (h0 j hj)

/-! ### 打ち切った周期台形則（仮定 A を外す補題）で使う初等的な部分 -/

/-- Laplace の積分の被積分関数：cosh η + sinh η·cos φ ＝ e^η·(1 − κ + κ·cos φ)、κ ＝ (1 − e^(−2η))/2。 -/
theorem laplace_factor (η φ : ℝ) :
    Real.cosh η + Real.sinh η * Real.cos φ
      = Real.exp η * (1 - (1 - Real.exp (-(2 * η))) / 2
          + (1 - Real.exp (-(2 * η))) / 2 * Real.cos φ) := by
  have h : Real.exp η * Real.exp (-(2 * η)) = Real.exp (-η) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.cosh_eq, Real.sinh_eq]
  linear_combination (-(1 - Real.cos φ) / 2) * h

/-- 山の外の項：0 ≤ x ≤ 1 なら (1 − x)^n ≤ e^(−n·x)。 -/
theorem peak_bound (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 - x) ^ n ≤ Real.exp (-((n : ℝ) * x)) := by
  have h : 1 - x ≤ Real.exp (-x) := Real.one_sub_le_exp_neg x
  have h2 : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ (by linarith) h n
  have e : Real.exp (-x) ^ n = Real.exp (-((n : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← e]; exact h2

/-- 山の中の下界（Bernoulli）：0 ≤ x、2·n·x ≤ 1 なら (1 − x)^n ≥ 1/2。 -/
theorem bernoulli_half (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h : 2 * (n : ℝ) * x ≤ 1) :
    1 / 2 ≤ (1 - x) ^ n := by
  have hx1 : x ≤ 1 ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · right; exact hn
    · left
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  rcases hx1 with hx1 | hn
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) n
    have e : (1 : ℝ) + -x = 1 - x := by ring
    rw [e] at hb
    linarith
  · subst hn; norm_num

/-- 積率母関数の評価：0 ≤ κ、1 ≤ c なら (1 − κ + κ·c)^n ≤ e^(n·κ·(c − 1))。 -/
theorem mgf_bound (κ c : ℝ) (n : ℕ) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    (1 - κ + κ * c) ^ n ≤ Real.exp ((n : ℝ) * (κ * (c - 1))) := by
  have h : 1 - κ + κ * c ≤ Real.exp (κ * (c - 1)) := by
    have := Real.add_one_le_exp (κ * (c - 1)); linarith
  have hpos : 0 ≤ 1 - κ + κ * c := by nlinarith
  have h2 := pow_le_pow_left₀ hpos h n
  rw [← Real.exp_nat_mul] at h2
  exact h2

/-- Chernoff の指数：λ ＝ N/(1.1·A) と取ると 0.55·A·λ² − λ·N ＝ −N²/(2.2·A)。 -/
theorem chernoff_exponent (A N : ℝ) (hA : 0 < A) :
    0.55 * A * (N / (1.1 * A)) ^ 2 - (N / (1.1 * A)) * N = -(N ^ 2 / (2.2 * A)) := by
  have hA' : A ≠ 0 := ne_of_gt hA
  field_simp
  ring

end MellinBarnes
