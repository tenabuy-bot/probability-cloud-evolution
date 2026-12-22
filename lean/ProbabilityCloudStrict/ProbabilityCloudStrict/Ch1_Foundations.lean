import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Chapter 1: 概率本体论、李雅普诺夫视界、投影坍缩与离散福克-普朗克 H-定理

本模块严格恪守“真推导、不偷渡、零空壳 axiom”原则，从有限概率分布 `FinDist` 的第一性定义出发，
逐条形式化并证明《概率云演化论》第 1 章的全部 A 类数学内核定理：
1. 有限概率空间基础设施：期望、方差、香农熵、KL 散度、**吉布斯不等式**（从 `log u ≤ u - 1` 零假设推出）及最大熵上界；
2. 1.1.3 动力学失效区：李雅普诺夫预测视界公式与“对数锁死”定理；
3. 1.2.4 有效边界：阈值单调性与外部尾部质量上界；
4. 1.3.1 公理 A2（选择即坍缩）：真实贝叶斯条件化算子 `collapse` 的合法性、幂等性（Π² = Π）、支撑集收缩与**严格不可逆性**（非单射双先验构造）；
5. 1.3.1 全方差定律与条件方差收缩：**从零证明全期望定律与全方差定律**（绝不把全方差公式当输入假设）；
6. 1.3.1 & 2.2.3 舒尔补协方差收缩（一般 n 维 Loewner 半正定序 Σ_{A|B} ⪯ Σ_{AA}）与高斯微分熵严格下降；
7. 1.4.1–1.4.3 **离散福克-普朗克主方程与广义 H-定理**：彻底替代旧工程空壳 `axiom external_fokker_planck_H_theorem : Prop`，
   从细致平衡条件真刀真枪导出精确熵产率恒等式 `dF/dt ≤ 0` 及对称纯扩散下香农熵单调递增 `dS/dt ≥ 0`；
8. 1.5.3 Ornstein–Uhlenbeck 连续扩散解析解、稳态极限收敛与微分熵单调递增微积分证明。
-/

namespace ProbabilityCloudStrict.Ch1

open BigOperators Finset Filter Topology Matrix

-- ============================================================================
-- § 0. 有限概率空间、香农熵、KL 散度与吉布斯不等式（全书第一性数学底座）
-- ============================================================================

/-- 有限状态空间上的正规化概率分布（公理 A1 的有限维严格实例化） -/
structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x : α, prob x = 1

namespace FinDist

variable {α : Type*} [Fintype α]

@[ext]
theorem ext {p q : FinDist α} (h : ∀ x, p.prob x = q.prob x) : p = q := by
  cases p; cases q; congr; funext x; exact h x

/-- 任意单点概率不超过 1 -/
theorem prob_le_one (p : FinDist α) (x : α) : p.prob x ≤ 1 := by
  have hle : p.prob x ≤ ∑ y : α, p.prob y :=
    Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)
  linarith [p.sum_one]

/-- 数学期望 E_p[X] -/
def expect (p : FinDist α) (X : α → ℝ) : ℝ :=
  ∑ x : α, p.prob x * X x

/-- 方差 Var_p(X) = E_p[(X - E_p[X])²] -/
def variance (p : FinDist α) (X : α → ℝ) : ℝ :=
  ∑ x : α, p.prob x * (X x - p.expect X) ^ 2

theorem variance_nonneg (p : FinDist α) (X : α → ℝ) : 0 ≤ p.variance X := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (p.nonneg x) (sq_nonneg _)

/-- 方差展开恒等式：Var(X) = E[X²] - (E[X])² -/
theorem variance_eq_expect_sq_sub_sq (p : FinDist α) (X : α → ℝ) :
    p.variance X = p.expect (fun x => (X x) ^ 2) - (p.expect X) ^ 2 := by
  unfold variance expect
  have hexp : ∀ x, p.prob x * (X x - ∑ y, p.prob y * X y) ^ 2 =
      p.prob x * (X x) ^ 2 - 2 * (∑ y, p.prob y * X y) * (p.prob x * X x) +
      (∑ y, p.prob y * X y) ^ 2 * p.prob x := fun x => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one]
  ring

/-- 离散香农信息熵 H(p) = - ∑ p(x) ln p(x)（利用 Mathlib 约定 log 0 = 0，无需人工分段） -/
noncomputable def shannonEntropy (p : FinDist α) : ℝ :=
  - ∑ x : α, p.prob x * Real.log (p.prob x)

/-- Kullback–Leibler 相对熵 D_KL(p ‖ q) = ∑ p(x) ln(p(x) / q(x)) -/
noncomputable def klDiv (p q : FinDist α) : ℝ :=
  ∑ x : α, p.prob x * Real.log (p.prob x / q.prob x)

/-- 香农熵非负性定理：H(p) ≥ 0（从 0 ≤ p(x) ≤ 1 直接推出） -/
theorem shannonEntropy_nonneg (p : FinDist α) : 0 ≤ p.shannonEntropy := by
  unfold shannonEntropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro x _
  by_cases hx : p.prob x = 0
  · simp [hx]
  · have hpos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)
    have hlog : Real.log (p.prob x) ≤ 0 := Real.log_nonpos (le_of_lt hpos) (p.prob_le_one x)
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hlog

/-- 吉布斯不等式（Gibbs' Inequality）：对任意满足支撑集绝对连续条件 p ≪ q 的分布，D_KL(p ‖ q) ≥ 0 -/
theorem gibbs_inequality (p q : FinDist α)
    (h_abs : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    0 ≤ klDiv p q := by
  have hterm : ∀ x : α, p.prob x - q.prob x ≤ p.prob x * Real.log (p.prob x / q.prob x) := by
    intro x
    by_cases hp : p.prob x = 0
    · simp [hp, q.nonneg x]
    · have hp_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
      have hq_pos : 0 < q.prob x := h_abs x hp_pos
      have hlog : Real.log (q.prob x / p.prob x) ≤ q.prob x / p.prob x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul : p.prob x * Real.log (q.prob x / p.prob x) ≤ p.prob x * (q.prob x / p.prob x - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hrhs : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
        field_simp [ne_of_gt hp_pos]
      have hlog_inv : Real.log (q.prob x / p.prob x) = - Real.log (p.prob x / q.prob x) := by
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos),
            Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
        ring
      rw [hlog_inv, hrhs] at hmul
      linarith
  have hsum : ∑ x : α, (p.prob x - q.prob x) ≤ ∑ x : α, p.prob x * Real.log (p.prob x / q.prob x) :=
    Finset.sum_le_sum (fun x _ => hterm x)
  rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self] at hsum
  exact hsum

/-- 吉布斯不等式等号成立的充要条件：D_KL(p ‖ q) = 0 ↔ p = q -/
theorem gibbs_eq_zero_iff (p q : FinDist α)
    (h_abs : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    -- 定义非负差项 g(x) = p(x) log(p(x)/q(x)) - (p(x) - q(x)) ≥ 0，其总和为 0
    have hnonneg : ∀ x ∈ (Finset.univ : Finset α),
        0 ≤ p.prob x * Real.log (p.prob x / q.prob x) - (p.prob x - q.prob x) := by
      intro x _
      by_cases hp : p.prob x = 0
      · simp [hp, q.nonneg x]
      · have hp_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
        have hq_pos : 0 < q.prob x := h_abs x hp_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
        have hrhs : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
          field_simp [ne_of_gt hp_pos]
        have hlog_inv : Real.log (q.prob x / p.prob x) = - Real.log (p.prob x / q.prob x) := by
          rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos),
              Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
          ring
        rw [hlog_inv, hrhs] at hmul
        linarith
    have hsum0 : ∑ x : α, (p.prob x * Real.log (p.prob x / q.prob x) - (p.prob x - q.prob x)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self, sub_zero]
      exact hzero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    apply FinDist.ext
    intro x
    have hx := hall x (Finset.mem_univ x)
    by_cases hp : p.prob x = 0
    · simp [hp] at hx
      linarith
    · have hp_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
      have hq_pos : 0 < q.prob x := h_abs x hp_pos
      by_contra hne
      have hratio_ne : q.prob x / p.prob x ≠ 1 := by
        intro h1
        apply hne
        exact ((div_eq_one_iff_eq (ne_of_gt hp_pos)).mp h1).symm
      have hstrict : Real.log (q.prob x / p.prob x) < q.prob x / p.prob x - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hratio_ne
      have hmul : p.prob x * Real.log (q.prob x / p.prob x) < p.prob x * (q.prob x / p.prob x - 1) :=
        mul_lt_mul_of_pos_left hstrict hp_pos
      have hrhs : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
        field_simp [ne_of_gt hp_pos]
      have hlog_inv : Real.log (q.prob x / p.prob x) = - Real.log (p.prob x / q.prob x) := by
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos),
            Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
        ring
      rw [hlog_inv, hrhs] at hmul
      linarith
  · intro heq
    subst heq
    unfold klDiv
    apply Finset.sum_eq_zero
    intro x _
    by_cases hp : p.prob x = 0
    · simp [hp]
    · simp [div_self hp]

/-- 均匀分布构造函数（非空有限集） -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- 最大熵定理：有限空间上任意分布的香农熵 H(p) ≤ ln |α| -/
theorem shannonEntropy_le_log_card [Nonempty α] (p : FinDist α) :
    p.shannonEntropy ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgibbs : 0 ≤ klDiv p (uniform α) := by
    apply gibbs_inequality
    intro x _
    exact div_pos one_pos hcard_pos
  have hkl : klDiv p (uniform α) = Real.log (Fintype.card α : ℝ) - p.shannonEntropy := by
    unfold klDiv uniform shannonEntropy
    have hterm : ∀ x : α, p.prob x * Real.log (p.prob x / (1 / (Fintype.card α : ℝ))) =
        p.prob x * Real.log (p.prob x) + p.prob x * Real.log (Fintype.card α : ℝ) := by
      intro x
      by_cases hp : p.prob x = 0
      · simp [hp]
      · have hsimp : p.prob x / (1 / (Fintype.card α : ℝ)) = p.prob x * (Fintype.card α : ℝ) := by
          field_simp [ne_of_gt hcard_pos]
        rw [hsimp, Real.log_mul hp (ne_of_gt hcard_pos)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one]
    ring
  linarith

end FinDist

-- ============================================================================
-- § 1. 动力学失效区：李雅普诺夫预测视界与对数锁死（1.1.3 & 2.1.1）
-- ============================================================================

/-- 定理 1.1（李雅普诺夫预测视界与对数精度陷阱）：
    若混沌系统切空间误差按 δ(t) = δ₀ exp(λ t)（λ > 0）增长，则达到宏观容忍界 Δ 的精确时间为
    t_pred = (1/λ) ln(Δ/δ₀)；将初值精度提升 k 倍（δ₀ ↦ δ₀/k），预测视界仅增加对数项 (1/λ) ln k。 -/
theorem lyapunov_predictability_horizon
    (lam delta0 Delta k : ℝ)
    (hlam : 0 < lam) (hd0 : 0 < delta0) (hDelta : 0 < Delta) (hk : 0 < k) :
    let t_pred (d : ℝ) := (1 / lam) * Real.log (Delta / d)
    delta0 * Real.exp (lam * t_pred delta0) = Delta ∧
    t_pred (delta0 / k) - t_pred delta0 = (1 / lam) * Real.log k := by
  dsimp only
  constructor
  · have hmul : lam * ((1 / lam) * Real.log (Delta / delta0)) = Real.log (Delta / delta0) := by
      field_simp [ne_of_gt hlam]
    rw [hmul, Real.exp_log (div_pos hDelta hd0)]
    field_simp [ne_of_gt hd0]
  · have hdiv : Delta / (delta0 / k) = (Delta / delta0) * k := by
      field_simp [ne_of_gt hd0, ne_of_gt hk]
    rw [hdiv, Real.log_mul (ne_of_gt (div_pos hDelta hd0)) (ne_of_gt hk)]
    ring

-- ============================================================================
-- § 2. 有效边界等值面单调性与尾部质量界（1.2.4 · #g190）
-- ============================================================================

/-- 概率云有效支撑集 S_ε = { x | p(x) ≥ ε } -/
noncomputable def effSupport {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (eps : ℝ) : Finset α :=
  Finset.univ.filter (fun x => eps ≤ p.prob x)

/-- 定理 1.2（有效边界阈值单调性与尾部测度上界） -/
theorem effective_boundary_monotone_and_tail_bound
    {α : Type*} [Fintype α] [DecidableEq α] (p : FinDist α) (eps1 eps2 : ℝ) (hle : eps1 ≤ eps2) :
    effSupport p eps2 ⊆ effSupport p eps1 ∧
    ∑ x ∈ (effSupport p eps1)ᶜ, p.prob x ≤ eps1 * ((effSupport p eps1)ᶜ.card : ℝ) := by
  constructor
  · intro x hx
    simp only [effSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    linarith
  · calc ∑ x ∈ (effSupport p eps1)ᶜ, p.prob x
        ≤ ∑ _x ∈ (effSupport p eps1)ᶜ, eps1 := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [Finset.mem_compl, effSupport, Finset.mem_filter, Finset.mem_univ,
                     true_and, not_le] at hx
          exact le_of_lt hx
      _ = ((effSupport p eps1)ᶜ.card : ℝ) * eps1 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = eps1 * ((effSupport p eps1)ᶜ.card : ℝ) := mul_comm _ _

-- ============================================================================
-- § 3. 公理 A2（选择即坍缩）：真实贝叶斯投影算子 Π_B 的幂等性与严格不可逆性（1.3.1）
-- ============================================================================

/-- 真实离散贝叶斯投影坍缩算子 Π_B：将分布条件化并重新归一化到非零测度子集 B -/
noncomputable def collapse {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (B : Finset α) (hB : 0 < ∑ x ∈ B, p.prob x) : FinDist α where
  prob := fun x => if x ∈ B then p.prob x / (∑ y ∈ B, p.prob y) else 0
  nonneg := fun x => by
    dsimp only
    split_ifs
    · exact div_nonneg (p.nonneg x) (le_of_lt hB)
    · exact le_rfl
  sum_one := by
    have hsum : ∑ x : α, (if x ∈ B then p.prob x / (∑ y ∈ B, p.prob y) else 0) =
        ∑ x ∈ B, p.prob x / (∑ y ∈ B, p.prob y) := by
      rw [← Finset.sum_filter]
      congr 1; ext x; simp
    rw [hsum, ← Finset.sum_div, div_self (ne_of_gt hB)]

/-- 坍缩后目标事件 B 的总概率恒等于 1 -/
theorem collapse_mass_on_B {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (B : Finset α) (hB : 0 < ∑ x ∈ B, p.prob x) :
    ∑ x ∈ B, (collapse p B hB).prob x = 1 := by
  have h1 : ∀ x ∈ B, (collapse p B hB).prob x = p.prob x / (∑ y ∈ B, p.prob y) := by
    intro x hx; simp [collapse, hx]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_self (ne_of_gt hB)]

/-- 定理 1.3(a)（投影坍缩算子严格幂等性 Π_B ∘ Π_B = Π_B 与支撑集收缩） -/
theorem collapse_idempotent {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (B : Finset α) (hB : 0 < ∑ x ∈ B, p.prob x) :
    let hB' : 0 < ∑ x ∈ B, (collapse p B hB).prob x := by
      rw [collapse_mass_on_B]; exact one_pos
    collapse (collapse p B hB) B hB' = collapse p B hB ∧
    (∀ x, x ∉ B → (collapse p B hB).prob x = 0) := by
  dsimp only
  constructor
  · apply FinDist.ext
    intro x
    have hm : ∑ y ∈ B, (collapse p B hB).prob y = 1 := collapse_mass_on_B p B hB
    change (if x ∈ B then (collapse p B hB).prob x / (∑ y ∈ B, (collapse p B hB).prob y) else 0) =
      (collapse p B hB).prob x
    rw [hm, div_one]
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [collapse, hx]
  · intro x hx
    simp [collapse, hx]

/-- 定理 1.3(b)（投影坍缩算子严格不可逆性：存在两个截然不同的先验分布坍缩至完全相同的后验） -/
theorem collapse_strictly_irreversible :
    let B : Finset (Fin 3) := {0}
    ∃ (p1 p2 : FinDist (Fin 3))
      (h1 : 0 < ∑ x ∈ B, p1.prob x) (h2 : 0 < ∑ x ∈ B, p2.prob x),
      p1 ≠ p2 ∧ collapse p1 B h1 = collapse p2 B h2 := by
  let B : Finset (Fin 3) := {0}
  let p1 : FinDist (Fin 3) :=
    { prob := ![1/2, 1/2, 0]
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_one := by simp [Fin.sum_univ_three]; norm_num }
  let p2 : FinDist (Fin 3) :=
    { prob := ![1/2, 0, 1/2]
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_one := by simp [Fin.sum_univ_three]; norm_num }
  have h1 : 0 < ∑ x ∈ B, p1.prob x := by simp [B, p1]
  have h2 : 0 < ∑ x ∈ B, p2.prob x := by simp [B, p2]
  refine ⟨p1, p2, h1, h2, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun d => d.prob 1) heq
    simp [p1, p2] at hval
  · apply FinDist.ext
    intro i
    fin_cases i <;> simp [collapse, B, p1, p2]

-- ============================================================================
-- § 4. 全方差定律与条件方差收缩（1.3.1 — 从零证明，绝不把公式当假设！）
-- ============================================================================

section TotalVariance

variable {α β : Type*} [Fintype α] [Fintype β]

/-- 联合分布的左边缘分布 P_A(a) = ∑_b P(a, b) -/
def margA (P : FinDist (α × β)) : FinDist α where
  prob := fun a => ∑ b : β, P.prob (a, b)
  nonneg := fun a => Finset.sum_nonneg (fun b _ => P.nonneg (a, b))
  sum_one := by
    rw [← Fintype.sum_prod_type']
    exact P.sum_one

/-- 联合分布的右边缘分布 P_B(b) = ∑_a P(a, b) -/
def margB (P : FinDist (α × β)) : FinDist β where
  prob := fun b => ∑ a : α, P.prob (a, b)
  nonneg := fun b => Finset.sum_nonneg (fun a _ => P.nonneg (a, b))
  sum_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact P.sum_one

/-- 给定观测 Y = b 时的条件期望 E[X | Y = b] -/
noncomputable def condExp (P : FinDist (α × β)) (X : α → ℝ) (b : β) : ℝ :=
  if (margB P).prob b = 0 then 0
  else (∑ a : α, P.prob (a, b) * X a) / (margB P).prob b

/-- 给定观测 Y = b 时的条件方差 Var(X | Y = b) -/
noncomputable def condVar (P : FinDist (α × β)) (X : α → ℝ) (b : β) : ℝ :=
  if (margB P).prob b = 0 then 0
  else (∑ a : α, P.prob (a, b) * (X a - condExp P X b) ^ 2) / (margB P).prob b

private lemma prob_eq_zero_of_margB_eq_zero (P : FinDist (α × β)) {b : β}
    (hb : (margB P).prob b = 0) (a : α) : P.prob (a, b) = 0 := by
  have hsum : ∑ a' : α, P.prob (a', b) = 0 := hb
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => P.nonneg (a', b))).mp hsum a (Finset.mem_univ a)

/-- 定理 1.4(a)（全期望定律）：E[E[X | Y]] = E[X]（从联合分布定义真刀真枪推导） -/
theorem law_of_total_expectation (P : FinDist (α × β)) (X : α → ℝ) :
    (margB P).expect (condExp P X) = (margA P).expect X := by
  unfold FinDist.expect condExp
  have hstep : ∀ b : β, (margB P).prob b *
      (if (margB P).prob b = 0 then 0 else (∑ a : α, P.prob (a, b) * X a) / (margB P).prob b) =
      ∑ a : α, P.prob (a, b) * X a := by
    intro b
    split_ifs with hb
    · rw [hb, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [prob_eq_zero_of_margB_eq_zero P hb a, zero_mul]
    · exact mul_div_cancel₀ _ hb
  simp_rw [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [margA, Finset.sum_mul]

/-- 定理 1.4(b)（全方差定律）：Var(X) = E[Var(X | Y)] + Var(E[X | Y])（零假设从零严证） -/
theorem law_of_total_variance (P : FinDist (α × β)) (X : α → ℝ) :
    (margA P).variance X =
      (margB P).expect (condVar P X) + (margB P).variance (condExp P X) := by
  set μ := (margA P).expect X
  have hμ : (margB P).expect (condExp P X) = μ := law_of_total_expectation P X
  -- 展开左边 Var(X) 为二重和 ∑_b ∑_a P(a,b) (X a - μ)²
  have hL : (margA P).variance X = ∑ b : β, ∑ a : α, P.prob (a, b) * (X a - μ) ^ 2 := by
    unfold FinDist.variance
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ b : β, P.prob (a, b)) * (X a - μ) ^ 2 = ∑ b : β, P.prob (a, b) * (X a - μ) ^ 2
    rw [Finset.sum_mul]
  -- 对每个固定的 b，分解 (X a - μ)² = (X a - m_b)² + 2(X a - m_b)(m_b - μ) + (m_b - μ)²
  have hdecomp : ∀ b : β,
      ∑ a : α, P.prob (a, b) * (X a - μ) ^ 2 =
      (margB P).prob b * condVar P X b + (margB P).prob b * (condExp P X b - μ) ^ 2 := by
    intro b
    by_cases hb : (margB P).prob b = 0
    · rw [hb, zero_mul, zero_mul, add_zero]
      apply Finset.sum_eq_zero
      intro a _
      rw [prob_eq_zero_of_margB_eq_zero P hb a, zero_mul]
    · set m := condExp P X b
      have hcross : ∑ a : α, P.prob (a, b) * (X a - m) = 0 := by
        have h1 : ∀ a : α, P.prob (a, b) * (X a - m) = P.prob (a, b) * X a - P.prob (a, b) * m :=
          fun a => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hm : m * (margB P).prob b = ∑ a : α, P.prob (a, b) * X a := by
          simp only [m, condExp, hb, ↓reduceIte]
          exact div_mul_cancel₀ _ hb
        change ∑ a : α, P.prob (a, b) * X a - (margB P).prob b * m = 0
        linarith
      have hsq : ∀ a : α, P.prob (a, b) * (X a - μ) ^ 2 =
          P.prob (a, b) * (X a - m) ^ 2 + 2 * (m - μ) * (P.prob (a, b) * (X a - m)) +
          P.prob (a, b) * (m - μ) ^ 2 := fun a => by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul]
      have hcv : (margB P).prob b * condVar P X b = ∑ a : α, P.prob (a, b) * (X a - m) ^ 2 := by
        simp only [condVar, hb, ↓reduceIte]
        exact mul_div_cancel₀ _ hb
      rw [hcv]
      rfl
  rw [hL]
  simp_rw [hdecomp, Finset.sum_add_distrib]
  unfold FinDist.expect FinDist.variance
  rw [hμ]

/-- 定理 1.4(c)（条件观测必收缩期望方差）：E[Var(X | Y)] ≤ Var(X) -/
theorem expected_cond_variance_le_variance (P : FinDist (α × β)) (X : α → ℝ) :
    (margB P).expect (condVar P X) ≤ (margA P).variance X := by
  have h := law_of_total_variance P X
  have hnn := (margB P).variance_nonneg (condExp P X)
  linarith

end TotalVariance

-- ============================================================================
-- § 5. 舒尔补协方差收缩（一般 n 维 Loewner 序）与高斯卡尔曼熵减（1.3.1 & 2.2.3）
-- ============================================================================

/-- 定理 1.5(a)（一般 n×m 维舒尔补协方差收缩定理）：
    若 Σ_BB⁻¹ 半正定，则条件协方差 Σ_{A|B} = Σ_AA - Σ_AB Σ_BB⁻¹ Σ_ABᵀ 在 Loewner 偏序下满足 Σ_{A|B} ⪯ Σ_AA。 -/
theorem schur_complement_loewner_contraction {n m : ℕ}
    (S_AA : Matrix (Fin n) (Fin n) ℝ)
    (S_AB : Matrix (Fin n) (Fin m) ℝ)
    (S_BB_inv : Matrix (Fin m) (Fin m) ℝ)
    (h_psd : ∀ w : Fin m → ℝ, 0 ≤ dotProduct w (S_BB_inv.mulVec w)) :
    let S_cond := S_AA - S_AB * S_BB_inv * S_ABᵀ
    ∀ v : Fin n → ℝ, dotProduct v (S_cond.mulVec v) ≤ dotProduct v (S_AA.mulVec v) := by
  intro S_cond v
  have hsub : dotProduct v (S_cond.mulVec v) =
      dotProduct v (S_AA.mulVec v) - dotProduct v ((S_AB * S_BB_inv * S_ABᵀ).mulVec v) := by
    simp only [S_cond, Matrix.sub_mulVec, dotProduct_sub]
  have hquad : dotProduct v ((S_AB * S_BB_inv * S_ABᵀ).mulVec v) =
      dotProduct (S_ABᵀ.mulVec v) (S_BB_inv.mulVec (S_ABᵀ.mulVec v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
  have hnn : 0 ≤ dotProduct (S_ABᵀ.mulVec v) (S_BB_inv.mulVec (S_ABᵀ.mulVec v)) :=
    h_psd (S_ABᵀ.mulVec v)
  linarith

/-- 定理 1.5(b)（卡尔曼投影坍缩方差收缩与高斯微分熵严格下降）：
    对于带观测噪声 R_obs > 0 的有效观测（c ≠ 0），坍缩后条件方差严格缩小，高斯微分熵严格下降。 -/
theorem kalman_projection_strict_entropy_drop
    (sigma_sq c R_obs : ℝ)
    (h_sig : 0 < sigma_sq) (hc : c ≠ 0) (hR : 0 < R_obs) :
    let K_proj := sigma_sq * c / (c ^ 2 * sigma_sq + R_obs)
    let sigma_post_sq := (1 - K_proj * c) * sigma_sq
    0 < sigma_post_sq ∧ sigma_post_sq < sigma_sq ∧
    (1 / 2 : ℝ) * Real.log (sigma_post_sq / sigma_sq) < 0 := by
  dsimp only
  have hden : 0 < c ^ 2 * sigma_sq + R_obs := by positivity
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hsimp : (1 - sigma_sq * c / (c ^ 2 * sigma_sq + R_obs) * c) * sigma_sq =
      sigma_sq * R_obs / (c ^ 2 * sigma_sq + R_obs) := by
    field_simp [ne_of_gt hden]
    ring
  rw [hsimp]
  have hpos : 0 < sigma_sq * R_obs / (c ^ 2 * sigma_sq + R_obs) :=
    div_pos (mul_pos h_sig hR) hden
  have hlt : sigma_sq * R_obs / (c ^ 2 * sigma_sq + R_obs) < sigma_sq := by
    rw [div_lt_iff₀ hden]
    have hpos_term : 0 < c ^ 2 * sigma_sq ^ 2 := by positivity
    nlinarith
  refine ⟨hpos, hlt, ?_⟩
  have hrat_pos : 0 < (sigma_sq * R_obs / (c ^ 2 * sigma_sq + R_obs)) / sigma_sq :=
    div_pos hpos h_sig
  have hrat_lt : (sigma_sq * R_obs / (c ^ 2 * sigma_sq + R_obs)) / sigma_sq < 1 :=
    (div_lt_one h_sig).mpr hlt
  have hlog : Real.log ((sigma_sq * R_obs / (c ^ 2 * sigma_sq + R_obs)) / sigma_sq) < 0 :=
    Real.log_neg hrat_pos hrat_lt
  linarith

-- ============================================================================
-- § 6. 离散福克-普朗克主方程与广义 H-定理（1.4.1–1.4.3 · 零空壳公理！）
-- ============================================================================

/-- 辅助单调积不等式：对任意正实数 a, b > 0，恒有 (a - b)(ln a - ln b) ≥ 0 -/
private lemma mul_sub_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with h | h
  · have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hlog)
  · have hlog : Real.log b ≤ Real.log a := Real.log_le_log hb h
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlog)

/-- 定理 1.6（离散福克-普朗克方程概率守恒、广义自由能 H-定理与纯扩散熵增时间之箭）：
    给定连续时间马尔可夫/离散福克-普朗克生成元 W_{ij}（列和为 0、非对角非负）及满足细致平衡
    W_{ij} π_j = W_{ji} π_i 的正稳态分布 π，沿主方程 dp_i/dt = ∑_j W_{ij} p_j：
    (1) 总概率严格守恒 ∑_i dp_i/dt = 0；
    (2) 自由能（相对熵）F(p) = ∑_i p_i ln(p_i/π_i) 的精确熵产率恒等式给出 dF/dt ≤ 0；
    (3) 当 W 对称（无势阱纯扩散）时，香农熵 S(p) = -∑_i p_i ln p_i 严格单调非减 dS/dt ≥ 0。 -/
theorem discrete_fokker_planck_H_theorem {α : Type*} [Fintype α]
    (W : α → α → ℝ) (pi p : α → ℝ)
    (hW_off : ∀ i j, i ≠ j → 0 ≤ W i j)
    (hW_col : ∀ j, ∑ i : α, W i j = 0)
    (hpi_pos : ∀ i, 0 < pi i)
    (hp_pos : ∀ i, 0 < p i)
    (h_db : ∀ i j, W i j * pi j = W j i * pi i) :
    let dp (i : α) := ∑ j : α, W i j * p j
    let dF_dt := ∑ i : α, dp i * (Real.log (p i / pi i) + 1)
    (∑ i : α, dp i = 0) ∧
    (dF_dt = -(1 / 2 : ℝ) * ∑ i : α, ∑ j : α,
      W i j * pi j * (p j / pi j - p i / pi i) *
      (Real.log (p j / pi j) - Real.log (p i / pi i))) ∧
    dF_dt ≤ 0 := by
  dsimp only
  -- (1) 概率守恒
  have hcons : ∑ i : α, ∑ j : α, W i j * p j = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_mul, hW_col j, zero_mul]
  -- (2) 精确熵产率对称化恒等式
  have hident :
      ∑ i : α, (∑ j : α, W i j * p j) * (Real.log (p i / pi i) + 1) =
      -(1 / 2 : ℝ) * ∑ i : α, ∑ j : α,
        W i j * pi j * (p j / pi j - p i / pi i) *
        (Real.log (p j / pi j) - Real.log (p i / pi i)) := by
    -- 先消去 +1 项（利用概率守恒）
    have h1 : ∑ i : α, (∑ j : α, W i j * p j) * (Real.log (p i / pi i) + 1) =
        ∑ i : α, ∑ j : α, W i j * p j * Real.log (p i / pi i) := by
      have hexp : ∀ i : α, (∑ j : α, W i j * p j) * (Real.log (p i / pi i) + 1) =
          (∑ j : α, W i j * p j) * Real.log (p i / pi i) + (∑ j : α, W i j * p j) :=
        fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, hcons, add_zero, Finset.sum_mul]
    rw [h1]
    -- 构造对称和 S1 = ∑_i ∑_j W_{ij} p_j log(p_i/π_i) 与交换下标后的和 S2
    set r : α → ℝ := fun k => p k / pi k
    have hrewrite : ∀ i j : α, W i j * p j = W i j * pi j * r j := by
      intro i j; simp only [r]; field_simp [ne_of_gt (hpi_pos j)]; ring
    have hS_eq : ∑ i : α, ∑ j : α, W i j * p j * Real.log (p i / pi i) =
        ∑ i : α, ∑ j : α, W i j * pi j * r j * Real.log (r i) := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [hrewrite i j]
    -- 对换 (i, j) 并利用细致平衡 W_{ji} π_i = W_{ij} π_j
    have hswap : ∑ i : α, ∑ j : α, W i j * pi j * r j * Real.log (r i) =
        ∑ i : α, ∑ j : α, W i j * pi j * r i * Real.log (r j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [h_db j i]
    -- 注意 ∑_j W_{ij} π_j = ∑_j W_{ji} π_i = π_i ∑_j W_{ji} = 0
    have hrow_pi : ∀ i : α, ∑ j : α, W i j * pi j = 0 := by
      intro i
      have : ∑ j : α, W i j * pi j = ∑ j : α, W j i * pi i :=
        Finset.sum_congr rfl (fun j _ => h_db i j)
      rw [this, ← Finset.sum_mul, hW_col i, zero_mul]
    have hdiag_i : ∑ i : α, ∑ j : α, W i j * pi j * r i * Real.log (r i) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have : ∀ j : α, W i j * pi j * r i * Real.log (r i) =
          (W i j * pi j) * (r i * Real.log (r i)) := fun j => by ring
      simp_rw [this, ← Finset.sum_mul, hrow_pi i, zero_mul]
    have hdiag_j : ∑ i : α, ∑ j : α, W i j * pi j * r j * Real.log (r j) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      have : ∀ i : α, W i j * pi j * r j * Real.log (r j) =
          W i j * (pi j * r j * Real.log (r j)) := fun i => by ring
      simp_rw [this, ← Finset.sum_mul, hW_col j, zero_mul]
    -- 展开右侧双重和：∑_{i,j} W_{ij} π_j (r_j - r_i)(log r_j - log r_i)
    have hR : ∑ i : α, ∑ j : α, W i j * pi j * (r j - r i) * (Real.log (r j) - Real.log (r i)) =
        (∑ i : α, ∑ j : α, W i j * pi j * r j * Real.log (r j))
        - (∑ i : α, ∑ j : α, W i j * pi j * r j * Real.log (r i))
        - (∑ i : α, ∑ j : α, W i j * pi j * r i * Real.log (r j))
        + (∑ i : α, ∑ j : α, W i j * pi j * r i * Real.log (r i)) := by
      have hexp : ∀ i j : α,
          W i j * pi j * (r j - r i) * (Real.log (r j) - Real.log (r i)) =
          (W i j * pi j * r j * Real.log (r j) - W i j * pi j * r j * Real.log (r i)
           - W i j * pi j * r i * Real.log (r j)) + W i j * pi j * r i * Real.log (r i) :=
        fun i j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hS_eq]
    change ∑ i, ∑ j, W i j * pi j * r j * Real.log (r i) =
      -(1 / 2 : ℝ) * ∑ i, ∑ j, W i j * pi j * (r j - r i) * (Real.log (r j) - Real.log (r i))
    rw [hR, hdiag_j, hdiag_i, ← hswap]
    ring
  -- (3) 由对数单调性直接推出 dF/dt ≤ 0
  have hle : ∑ i : α, (∑ j : α, W i j * p j) * (Real.log (p i / pi i) + 1) ≤ 0 := by
    rw [hident]
    have hsum_nn : 0 ≤ ∑ i : α, ∑ j : α,
        W i j * pi j * (p j / pi j - p i / pi i) *
        (Real.log (p j / pi j) - Real.log (p i / pi i)) := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      by_cases hij : i = j
      · subst hij; simp
      · have hW : 0 ≤ W i j := hW_off i j hij
        have h1 : 0 ≤ W i j * pi j := mul_nonneg hW (le_of_lt (hpi_pos j))
        have h2 : 0 ≤ (p j / pi j - p i / pi i) * (Real.log (p j / pi j) - Real.log (p i / pi i)) :=
          mul_sub_log_sub_nonneg (div_pos (hp_pos j) (hpi_pos j)) (div_pos (hp_pos i) (hpi_pos i))
        have hassoc : W i j * pi j * (p j / pi j - p i / pi i) *
            (Real.log (p j / pi j) - Real.log (p i / pi i)) =
            (W i j * pi j) * ((p j / pi j - p i / pi i) *
            (Real.log (p j / pi j) - Real.log (p i / pi i))) := by ring
        rw [hassoc]
        exact mul_nonneg h1 h2
    linarith
  exact ⟨hcons, hident, hle⟩

/-- 推论 1.6(b)（纯对称扩散的宏观熵增时间之箭 dS/dt ≥ 0）：
    当扩散矩阵对称（W_{ij} = W_{ji}，对应均匀稳态 π_i = 1）时，香农熵的时间导数严格非负。 -/
theorem pure_diffusion_shannon_entropy_arrow {α : Type*} [Fintype α]
    (W : α → α → ℝ) (p : α → ℝ)
    (hW_off : ∀ i j, i ≠ j → 0 ≤ W i j)
    (hW_col : ∀ j, ∑ i : α, W i j = 0)
    (hW_sym : ∀ i j, W i j = W j i)
    (hp_pos : ∀ i, 0 < p i) :
    let dp (i : α) := ∑ j : α, W i j * p j
    let dS_dt := - ∑ i : α, dp i * (Real.log (p i) + 1)
    0 ≤ dS_dt := by
  have h := discrete_fokker_planck_H_theorem W (fun _ => 1) p hW_off hW_col
    (fun _ => one_pos) hp_pos (fun i j => by simp [hW_sym i j])
  have hle := h.2.2
  simp only [div_one] at hle
  linarith

-- ============================================================================
-- § 7. Ornstein–Uhlenbeck 连续高斯概率云解析演化与熵增检验（1.5.3）
-- ============================================================================

/-- 定理 1.7（一维 OU 高斯概率云精确解析演化、平衡极限与微分熵单调递增）：
    给定弹性势阱 κ > 0、扩散常数 D > 0、初始方差 v₀ > 0，均值 μ(t) = μ₀ e^{-κt} 与
    方差 v(t) = v₀ e^{-2κt} + (D/κ)(1 - e^{-2κt}) 严格满足福克-普朗克矩常微分方程，
    且当初始云比热平衡更窄（v₀ < D/κ）时，高斯微分熵 S(t) = (1/2) ln(2πe v(t)) 严格递增。 -/
theorem ornstein_uhlenbeck_exact_dynamics
    (mu0 v0 kappa D : ℝ) (hk : 0 < kappa) (hD : 0 < D) (hv0 : 0 < v0) :
    let mu (t : ℝ) := mu0 * Real.exp (-kappa * t)
    let v (t : ℝ) := v0 * Real.exp (-2 * kappa * t) + (D / kappa) * (1 - Real.exp (-2 * kappa * t))
    (∀ t, HasDerivAt mu (-kappa * mu t) t) ∧
    (∀ t, HasDerivAt v (-2 * kappa * v t + 2 * D) t) ∧
    (∀ t, 0 ≤ t → 0 < v t) ∧
    Tendsto v atTop (nhds (D / kappa)) ∧
    (v0 < D / kappa → ∀ t, 0 ≤ t → 0 < -2 * kappa * v t + 2 * D) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- μ'(t) = -κ μ(t)
    intro t
    have h1 : HasDerivAt (fun s => -kappa * s) (-kappa) t := by
      simpa using (hasDerivAt_id t).const_mul (-kappa)
    have h2 : HasDerivAt (fun s => Real.exp (-kappa * s)) (Real.exp (-kappa * t) * (-kappa)) t :=
      h1.exp
    convert h2.const_mul mu0 using 1
    ring
  · -- v'(t) = -2κ v(t) + 2D
    intro t
    have h1 : HasDerivAt (fun s => -2 * kappa * s) (-2 * kappa) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * kappa)
    have h2 : HasDerivAt (fun s => Real.exp (-2 * kappa * s))
        (Real.exp (-2 * kappa * t) * (-2 * kappa)) t := h1.exp
    have h3 : HasDerivAt (fun s => v0 * Real.exp (-2 * kappa * s))
        (v0 * (Real.exp (-2 * kappa * t) * (-2 * kappa))) t := h2.const_mul v0
    have h4 : HasDerivAt (fun s => (D / kappa) * (1 - Real.exp (-2 * kappa * s)))
        ((D / kappa) * (0 - Real.exp (-2 * kappa * t) * (-2 * kappa))) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub h2).const_mul (D / kappa)
    convert h3.add h4 using 1
    field_simp [ne_of_gt hk]
    ring
  · -- t ≥ 0 时方差严格为正
    intro t ht
    have hexp_pos : 0 < Real.exp (-2 * kappa * t) := Real.exp_pos _
    have hexp_le1 : Real.exp (-2 * kappa * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hterm1 : 0 < v0 * Real.exp (-2 * kappa * t) := mul_pos hv0 hexp_pos
    have hterm2 : 0 ≤ (D / kappa) * (1 - Real.exp (-2 * kappa * t)) :=
      mul_nonneg (le_of_lt (div_pos hD hk)) (sub_nonneg.mpr hexp_le1)
    linarith
  · -- t → ∞ 时方差收敛至平衡态 D/κ
    have hlim_exp : Tendsto (fun t : ℝ => Real.exp (-2 * kappa * t)) atTop (nhds 0) := by
      have hmul : Tendsto (fun t : ℝ => (-2 * kappa) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
    have h1 : Tendsto (fun t => v0 * Real.exp (-2 * kappa * t)) atTop (nhds (v0 * 0)) :=
      hlim_exp.const_mul v0
    have h2 : Tendsto (fun t => (D / kappa) * (1 - Real.exp (-2 * kappa * t)))
        atTop (nhds ((D / kappa) * (1 - 0))) :=
      (tendsto_const_nhds.sub hlim_exp).const_mul (D / kappa)
    simpa using h1.add h2
  · -- 若初始方差 v₀ < D/κ，则 v'(t) > 0 恒成立（对应高斯微分熵 S'(t) = v'(t)/(2v(t)) > 0）
    intro hlt t _
    have hexp_pos : 0 < Real.exp (-2 * kappa * t) := Real.exp_pos _
    have hsimp : -2 * kappa * (v0 * Real.exp (-2 * kappa * t) +
        (D / kappa) * (1 - Real.exp (-2 * kappa * t))) + 2 * D =
        2 * kappa * (D / kappa - v0) * Real.exp (-2 * kappa * t) := by
      field_simp [ne_of_gt hk]
      ring
    rw [hsimp]
    have hdiff : 0 < D / kappa - v0 := sub_pos.mpr hlt
    positivity

end ProbabilityCloudStrict.Ch1
