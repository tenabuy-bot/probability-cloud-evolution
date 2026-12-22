import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chapter 4: 艾根错误灾变阈值、全域严格大于算法宇宙与停机不可判定边界

本模块诚实分离《概率云演化论》第 4 章中可严格形式化的数学边界（Layer A）与科学史综述/价值定向哲学（Layer C）：
1. **艾根错误灾变阈值定理（4.2 第三跃迁 · #g423）**：
   从单碱基复制保真度 q ∈ (0, 1)、选择优势 σ > 1 出发，严格证明精确自复制存续条件
   σ · q^L > 1 ↔ L < ln σ / (-ln q)，并由 `ln q ≤ q - 1` 推导出经典近似上界 `ln σ / (1 - q)`；
2. **全域严格大于算法宇宙定理（4.3 · #g290–#g292）**：
   用康托对角线法零假设证明不存在从可数程序集 ℕ 到一切判定问题 `ℕ → Bool` 的满射；
3. **停机问题不可判定性定理（4.3 · #g291–#g292）**：
   在任何支持对角自引用的计算模型中，零假设证明不存在总停机判定算法 `halts : ℕ → ℕ → Bool`。
-/

namespace ProbabilityCloudStrict.Ch4

-- ============================================================================
-- § 1. 艾根错误灾变阈值定理（4.2 第三跃迁 · QT45 核酶动力学底座）
-- ============================================================================

/-- 定理 4.1（艾根错误灾变精确阈值与线性近似上界）：
    给定单碱基复制正确率 q ∈ (0, 1)、选择优势因子 σ > 1、序列长度 L ∈ ℝ，
    (1) 信息不被突变噪声冲毁的充要条件为 σ · q^L > 1 ↔ L < ln σ / (-ln q)；
    (2) 精确阈值严格受控于经典一阶近似式：ln σ / (-ln q) ≤ ln σ / (1 - q)。 -/
theorem eigen_error_catastrophe_threshold (sigma q L : ℝ)
    (hsig : 1 < sigma) (hq0 : 0 < q) (hq1 : q < 1) :
    (1 < sigma * q ^ L ↔ L < Real.log sigma / (-Real.log q)) ∧
    Real.log sigma / (-Real.log q) ≤ Real.log sigma / (1 - q) := by
  have hsig_pos : 0 < sigma := by linarith
  have hlog_sig_pos : 0 < Real.log sigma := Real.log_pos hsig
  have hlog_q_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hneg_log_q_pos : 0 < -Real.log q := neg_pos.mpr hlog_q_neg
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  constructor
  · have hrpow_pos : 0 < q ^ L := Real.rpow_pos_of_pos hq0 L
    have hprod_pos : 0 < sigma * q ^ L := mul_pos hsig_pos hrpow_pos
    constructor
    · intro hgt
      have hlog : Real.log 1 < Real.log (sigma * q ^ L) := Real.log_lt_log one_pos hgt
      rw [Real.log_one, Real.log_mul (ne_of_gt hsig_pos) (ne_of_gt hrpow_pos),
          Real.log_rpow hq0] at hlog
      rw [lt_div_iff₀ hneg_log_q_pos]
      linarith
    · intro hlt
      rw [lt_div_iff₀ hneg_log_q_pos] at hlt
      have hlog : Real.log 1 < Real.log (sigma * q ^ L) := by
        rw [Real.log_one, Real.log_mul (ne_of_gt hsig_pos) (ne_of_gt hrpow_pos),
            Real.log_rpow hq0]
        linarith
      exact (Real.log_lt_log_iff one_pos hprod_pos).mp hlog
  · -- 由 ln q ≤ q - 1 得 1 - q ≤ -ln q，从而 ln σ / (-ln q) ≤ ln σ / (1 - q)
    have hle : 1 - q ≤ -Real.log q := by
      have := Real.log_le_sub_one_of_pos hq0
      linarith
    exact div_le_div_of_nonneg_left (le_of_lt hlog_sig_pos) h1q_pos hle

-- ============================================================================
-- § 2. 全域严格超越算法宇宙 & 停机不可判定性（4.3 · #g290–#g292）
-- ============================================================================

/-- 定理 4.2（全域 ⊋ 算法宇宙）：
    不存在从可数程序编号 ℕ 到全部判定函数 `ℕ → Bool` 的满射。
    这严格证明离散图灵算法宇宙在基数上只是数学全域的真子集。 -/
theorem cantor_universal_strictly_exceeds_algorithmic :
    ¬ ∃ enumerate : ℕ → (ℕ → Bool), Function.Surjective enumerate := by
  rintro ⟨enumerate, hsurj⟩
  let diag : ℕ → Bool := fun n => !(enumerate n n)
  obtain ⟨e, he⟩ := hsurj diag
  have hcontra := congrFun he e
  simp only [diag] at hcontra
  cases hval : enumerate e e <;> simp [hval] at hcontra

/-- 抽象通用计算模型：程序编号 e 在输入 x 上要么停机返回 `some b`，要么无限循环 `none` -/
structure DiagonalComputationalModel where
  eval : ℕ → ℕ → Option Bool
  /-- 可构造对角反身程序：对任意布尔判据 h，存在程序 d 使得“h(n) = true 时死循环，否则停机” -/
  diagonal_construct :
    ∀ h : ℕ → Bool, ∃ d : ℕ, ∀ n : ℕ, eval d n = if h n then none else some true

/-- 定理 4.3（停机问题不可判定性定理）：
    在任何支持对角构造的通用计算模型中，不存在全函数 `halts : ℕ → ℕ → Bool`
    能对所有程序 e 与输入 x 正确判定 `eval e x` 是否停机。 -/
theorem halting_problem_undecidable (M : DiagonalComputationalModel) :
    ¬ ∃ halts : ℕ → ℕ → Bool, ∀ e x : ℕ, halts e x = true ↔ (M.eval e x).isSome := by
  rintro ⟨halts, hspec⟩
  obtain ⟨d, hd⟩ := M.diagonal_construct (fun n => halts n n)
  have h1 := hspec d d
  have h2 := hd d
  cases hval : halts d d
  · -- halts d d = false ⇒ eval d d = some true ⇒ isSome = true ⇒ halts d d = true，矛盾
    rw [hval] at h2 h1
    simp only [Bool.false_eq_true, false_iff, Bool.false_eq_true, ↓reduceIte,
               Option.isSome_some] at h1 h2
    exact h1 (by rw [h2]; rfl)
  · -- halts d d = true ⇒ eval d d = none ⇒ isSome = false，矛盾
    rw [hval] at h2 h1
    simp only [true_iff, ↓reduceIte] at h1 h2
    rw [h2] at h1
    simp at h1

end ProbabilityCloudStrict.Ch4
