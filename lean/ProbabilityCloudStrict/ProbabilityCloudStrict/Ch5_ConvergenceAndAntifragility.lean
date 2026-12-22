import ProbabilityCloudStrict.Ch1_Foundations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chapter 5: 广义向狭义的真·二阶渐近收敛、唯象偷渡反例与反脆弱概率底座

本模块彻底清算旧版 Lean 工程中最严重的“循环定义偷渡”(`Q - D + c * σ²`)与硬编码常数，
以严格数学标准逐条重构并审计《概率云演化论》第 5 章全部定理：
1. **5.3.1.1 标量均值替代的乘法坍缩失真**：显式构造双峰分布证 `E[Z_G · Z_R] = 0 ≠ 1/4 = E[Z_G] E[Z_R]`；
2. **5.3.2 真·O(σ²) 渐近收敛定理（零偷渡！）**：
   - 先用微积分中值定理证明任意二阶导有界 `|g''| ≤ M` 的光滑函数满足二次泰勒余项界；
   - 再对**任意有限概率分布** P 与随机变量 X，从零证明 `|E[g(X)] - g(E[X])| ≤ (M/2) · Var(X)`！
   - 证明方差 σ² → 0⁺ 时广义期望泛函真正以 O(σ²) 阶收敛至确定性单轨值 g(μ)；
3. **科学审计反例（四因子乘积不唯一定理）**：
   - 显式构造两个截然不同的函数 Q₁ = Z_G Z_R K_c 与 Q₂ = Z_G² Z_R K_c，
     两者均满足“任一因子归零则输出归零、全满为 1、各因子严格单调”，但在 (1/2, 1, 1) 处取值不等！
   - 形式化揭示：单靠边界零点无法唯一推出 Q = λ Z_G Z_R K_c，必须额外补充多重线性假设（C 类唯象模型）；
4. **5.3.2.4 秩由度非守恒与热力学账本自洽**；
5. **5.3.4.1 失败价值量化精确临界定理 + 反例审计**：
   - 严格证明单次证伪失败自信息量 > 3 次成功自信息量 **当且仅当** `1 - p < p³`（临界先验 p₃ ≈ 0.6823）；
   - 证明 p = 0.7 时严格成立，而 **p = 0.6 时严格不成立**（反例揭示“≥ 3 次”是有条件的，非无条件常数！）；
   - 证明离散均匀支撑集剪枝精确熵减 `ΔS = -ln(1 - m/N) > 0`；
6. **5.3.4.2 Kramers 势垒逃逸极限 + 内部最优探索率定理 + 拆穿“恰好 10%”**：
   - 严格证明 D → 0⁺ 时 `A exp(-ΔU / D) → 0`（序结态锁死）且 D > 0 时逃逸率严格为正；
   - 在显式“利用—探索”对数效用模型 `L(ε) = α ln(1 - ε) + β ln(ε)` 上，用吉布斯对数不等式一步全局严证
     唯一最优探索率落在开区间内部 `ε* = β / (α + β) ∈ (0, 1)`，且 `ε* = 1/10 ↔ α = 9β`！
-/

namespace ProbabilityCloudStrict.Ch5

open BigOperators Finset Filter Topology ProbabilityCloudStrict.Ch1

-- ============================================================================
-- § 1. 标量均值替代导致的乘法坍缩失真（5.3.1.1）
-- ============================================================================

/-- 定理 5.1（双峰探索期标量均值替代失真定理）：
    当系统等概率处于两条互斥路线 (Z_G=1, Z_R=0) 与 (Z_G=0, Z_R=1) 时，
    真实期望乘积产出 E[Z_G · Z_R] = 0，而均值乘积 E[Z_G] · E[Z_R] = 1/4 ≠ 0，
    形式化证明在多峰高方差区直接代均值进狭义方程必然产生结构性误判。 -/
theorem jensen_multiplicative_distortion_counterexample :
    ∃ (P : FinDist (Fin 2)) (ZG ZR : Fin 2 → ℝ),
      P.expect (fun i => ZG i * ZR i) = 0 ∧
      P.expect ZG * P.expect ZR = 1 / 4 ∧
      P.expect (fun i => ZG i * ZR i) ≠ P.expect ZG * P.expect ZR := by
  let P : FinDist (Fin 2) :=
    { prob := ![1 / 2, 1 / 2]
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_one := by simp [Fin.sum_univ_two]; norm_num }
  let ZG : Fin 2 → ℝ := ![1, 0]
  let ZR : Fin 2 → ℝ := ![0, 1]
  refine ⟨P, ZG, ZR, ?_, ?_, ?_⟩
  · unfold FinDist.expect; simp [P, ZG, ZR, Fin.sum_univ_two]
  · unfold FinDist.expect; simp [P, ZG, ZR, Fin.sum_univ_two]; norm_num
  · unfold FinDist.expect; simp [P, ZG, ZR, Fin.sum_univ_two]

-- ============================================================================
-- § 2. 真·O(σ²) 二阶泰勒渐近收敛定理（5.3.2 — 零偷渡！）
-- ============================================================================

/-- 辅助引理（微积分二次泰勒余项界）：
    若光滑函数 g : ℝ → ℝ 处处一阶、二阶可导且 |g''(t)| ≤ M（M ≥ 0），
    则对任意 x, μ ∈ ℝ，恒有 |g(x) - g(μ) - g'(μ)(x - μ)| ≤ (M / 2) (x - μ)²。 -/
theorem quadratic_taylor_remainder_bound
    (g g' g'' : ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hg'' : ∀ t, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t, |g'' t| ≤ M)
    (mu x : ℝ) :
    |g x - g mu - g' mu * (x - mu)| ≤ (M / 2) * (x - mu) ^ 2 := by
  by_cases hxm : x = mu
  · subst hxm; simp
  · -- 先证 |g'(c) - g'(mu)| ≤ M * |c - mu|（对 g' 用拉格朗日中值定理）
    have hlip : ∀ c : ℝ, |g' c - g' mu| ≤ M * |c - mu| := by
      intro c
      have hdiff : Differentiable ℝ g' := fun t => (hg'' t).differentiableAt
      have hderiv_bound : ∀ t, ‖deriv g' t‖ ≤ M := by
        intro t
        rw [(hg'' t).deriv, Real.norm_eq_abs]
        exact hbound t
      have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
        (fun t _ => hdiff t) (fun t _ => hderiv_bound t) convex_univ (Set.mem_univ mu) (Set.mem_univ c)
      simpa [Real.norm_eq_abs] using hnorm
    -- 对 h(t) = g(t) - g(mu) - g'(mu)(t - mu) 与 q(t) = (t - mu)² 应用柯西中值定理
    let h : ℝ → ℝ := fun t => g t - g mu - g' mu * (t - mu)
    let q : ℝ → ℝ := fun t => (t - mu) ^ 2
    have hh' : ∀ t, HasDerivAt h (g' t - g' mu) t := by
      intro t
      have h1 := (hg' t).sub (hasDerivAt_const t (g mu))
      have h2 := ((hasDerivAt_id t).sub (hasDerivAt_const t mu)).const_mul (g' mu)
      convert h1.sub h2 using 1; ring
    have hq' : ∀ t, HasDerivAt q (2 * (t - mu)) t := by
      intro t
      have h1 := (hasDerivAt_id t).sub (hasDerivAt_const t mu)
      convert h1.pow 2 using 1
      simp only [id_eq]; ring
    have h_cauchy : ∃ c : ℝ, |c - mu| ≤ |x - mu| ∧
        (2 * (c - mu)) * (h x - h mu) = (g' c - g' mu) * (q x - q mu) ∧ c ≠ mu := by
      rcases lt_or_gt_of_ne hxm with hlt | hgt
      · obtain ⟨c, ⟨hc1, hc2⟩, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h (fun t => g' t - g' mu) hlt
          (fun t _ => (hh' t).continuousAt.continuousWithinAt) (fun t _ => hh' t)
          q (fun t => 2 * (t - mu))
          (fun t _ => (hq' t).continuousAt.continuousWithinAt) (fun t _ => hq' t)
        refine ⟨c, ?_, ?_, by linarith⟩
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
        · linarith
      · obtain ⟨c, ⟨hc1, hc2⟩, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h (fun t => g' t - g' mu) hgt
          (fun t _ => (hh' t).continuousAt.continuousWithinAt) (fun t _ => hh' t)
          q (fun t => 2 * (t - mu))
          (fun t _ => (hq' t).continuousAt.continuousWithinAt) (fun t _ => hq' t)
        refine ⟨c, ?_, ?_, by linarith⟩
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        · linarith
    obtain ⟨c, _, heq, hcne⟩ := h_cauchy
    have hhmu : h mu = 0 := by simp [h]
    have hqmu : q mu = 0 := by simp [q]
    rw [hhmu, hqmu, sub_zero, sub_zero] at heq
    have hc_abs_pos : 0 < |c - mu| := abs_pos.mpr (sub_ne_zero.mpr hcne)
    have hmul_abs : (2 * |c - mu|) * |h x| = |g' c - g' mu| * (x - mu) ^ 2 := by
      have hL : |2 * (c - mu) * h x| = (2 * |c - mu|) * |h x| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hR : |(g' c - g' mu) * (x - mu) ^ 2| = |g' c - g' mu| * (x - mu) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x - mu))]
      rw [← hL, ← hR]
      exact congrArg abs heq
    have hineq : (2 * |c - mu|) * |h x| ≤ (M * |c - mu|) * (x - mu) ^ 2 := by
      rw [hmul_abs]
      exact mul_le_mul_of_nonneg_right (hlip c) (sq_nonneg _)
    have hfinal : (2 * |c - mu|) * |h x| ≤ (2 * |c - mu|) * ((M / 2) * (x - mu) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hfinal (by positivity)

/-- 定理 5.2（广义向狭义的真·O(σ²) 渐近收敛定理 — 彻底替换旧版 `Q - D + c * σ²` 偷渡）：
    对任意有限概率分布 P、随机变量 X（均值 μ = E[X]、方差 σ² = Var(X)）与任意二阶导有界 |g''| ≤ M
    的秩序漂移做功函数 g，广义泛函期望 E_P[g(X)] 与狭义单轨确定性值 g(μ) 的误差严格受控于：
        |E_P[g(X)] - g(μ)| ≤ (M / 2) · Var_P(X) = (M / 2) · σ²！
    因此当 σ² → 0⁺ 时，广义泛函真正收敛至狭义单轨方程，无需任何循环假设。 -/
theorem taylor_second_order_convergence_bound {α : Type*} [Fintype α]
    (P : FinDist α) (X : α → ℝ)
    (g g' g'' : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hg'' : ∀ t, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t, |g'' t| ≤ M) :
    |P.expect (fun a => g (X a)) - g (P.expect X)| ≤ (M / 2) * P.variance X := by
  set mu := P.expect X
  -- 关键一步：一阶泰勒项的期望严格为零 ∑ P(a) * g'(μ) * (X a - μ) = 0
  have hfirst_zero : ∑ a : α, P.prob a * (g' mu * (X a - mu)) = 0 := by
    have hexp : ∀ a : α, P.prob a * (g' mu * (X a - mu)) =
        g' mu * (P.prob a * X a - P.prob a * mu) := fun a => by ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one]
    change g' mu * (mu - 1 * mu) = 0
    ring
  -- 写出精确残差表达：E[g(X)] - g(μ) = ∑ P(a) * (g(X a) - g(μ) - g'(μ)(X a - μ))
  have hdiff : P.expect (fun a => g (X a)) - g mu =
      ∑ a : α, P.prob a * (g (X a) - g mu - g' mu * (X a - mu)) := by
    have hsplit : ∀ a : α, P.prob a * (g (X a) - g mu - g' mu * (X a - mu)) =
        P.prob a * g (X a) - P.prob a * g mu - P.prob a * (g' mu * (X a - mu)) :=
      fun a => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, hfirst_zero]
    unfold FinDist.expect
    ring
  rw [hdiff]
  calc |∑ a : α, P.prob a * (g (X a) - g mu - g' mu * (X a - mu))|
      ≤ ∑ a : α, |P.prob a * (g (X a) - g mu - g' mu * (X a - mu))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, P.prob a * |g (X a) - g mu - g' mu * (X a - mu)| := by
        apply Finset.sum_congr rfl; intro a _
        rw [abs_mul, abs_of_nonneg (P.nonneg a)]
    _ ≤ ∑ a : α, P.prob a * ((M / 2) * (X a - mu) ^ 2) := by
        apply Finset.sum_le_sum; intro a _
        exact mul_le_mul_of_nonneg_left
          (quadratic_taylor_remainder_bound g g' g'' M hM hg' hg'' hbound mu (X a)) (P.nonneg a)
    _ = (M / 2) * P.variance X := by
        unfold FinDist.variance
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring

-- ============================================================================
-- § 3. 科学审计反例：四因子乘积 Q = λ · Z_G · Z_R · K_c 的非唯一性（5.3.2.3）
-- ============================================================================

/-- 科学审计反例 5.3（四因子乘积不唯一定理）：
    原书 5.3.2.3 仅凭“四因子任一为零则输出归零 + 各因子单调 + 全满为 1”便宣称导出唯一乘积形式
    Q = λ · Z_G · Z_R · K_c。本定理显式构造两个不同函数 Q₁, Q₂ 同时满足全部边界与单调条件，
    却在内部点 (1/2, 1, 1) 取值不等，严格证明该乘积式需额外补充多重线性公理（属 Layer B/C 唯象模型）。 -/
theorem non_uniqueness_of_four_factor_product_audit :
    let Q1 (zG zR kC : ℝ) : ℝ := zG * zR * kC
    let Q2 (zG zR kC : ℝ) : ℝ := zG ^ 2 * zR * kC
    -- (1) 两者都满足一票归零律
    (∀ zG zR kC, (zG = 0 ∨ zR = 0 ∨ kC = 0) → Q1 zG zR kC = 0 ∧ Q2 zG zR kC = 0) ∧
    -- (2) 两者都在全满点 (1, 1, 1) 归一化为 1
    (Q1 1 1 1 = 1 ∧ Q2 1 1 1 = 1) ∧
    -- (3) 两者都在 (0, 1]³ 上关于第一变量严格单调
    (∀ a b zR kC, 0 < a → a < b → 0 < zR → 0 < kC →
      Q1 a zR kC < Q1 b zR kC ∧ Q2 a zR kC < Q2 b zR kC) ∧
    -- (4) 但两者在内部点严格不同！
    Q1 (1 / 2) 1 1 ≠ Q2 (1 / 2) 1 1 := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · intro zG zR kC h
    rcases h with rfl | rfl | rfl <;> simp
  · intro a b zR kC ha hab hz hk
    have hzk : 0 < zR * kC := mul_pos hz hk
    have hsq : a ^ 2 < b ^ 2 := by nlinarith
    constructor <;> nlinarith

-- ============================================================================
-- § 4. 开放系统秩由度非守恒与兰道尔热力学账本自洽（5.3.2.4 · #g44）
-- ============================================================================

/-- 定理 5.4（开放耗散系统秩由度非守恒与兰道尔总熵增自洽） -/
theorem open_dissipative_non_conservation_and_landauer
    (Q D delta_I delta_S_env : ℝ) (hD : 0 < D) (hLandauer : delta_I ≤ delta_S_env) :
    (Q = 0 → Q - D < 0) ∧
    (D < Q → 0 < Q - D) ∧
    0 ≤ (-delta_I) + delta_S_env := by
  refine ⟨fun hQ => by linarith, fun hgt => by linarith, by linarith⟩

-- ============================================================================
-- § 5. 失败价值量化精确临界定理与反例审计（5.3.4.1 · #g487）
-- ============================================================================

/-- 香农自信息量（惊奇度）I(p) = -ln p -/
noncomputable def selfInfo (p : ℝ) : ℝ := -Real.log p

/-- 定理 5.5(a)（失败自信息量超越 1 次 / 3 次成功的精确充要条件 + 戳穿无条件“≥ 3 倍”）：
    对先验成功率 p ∈ (0, 1)：
    (1) 单次失败自信息量 > 单次成功自信息量 ↔ p > 1/2；
    (2) 单次失败自信息量 > 3 次成功自信息量之和 ↔ 1 - p < p³（唯一实临界点 p₃ ≈ 0.682328）；
    (3) 当 p = 0.7（高于 p₃）时，严格成立 I(1-p) > 3 I(p)；
    (4) **诚实反例**：当 p = 0.6（低于 p₃）时，I(1-0.6) < 3 I(0.6)，“≥ 3 次成功”严格失效！ -/
theorem failure_self_information_exact_threshold :
    (∀ p : ℝ, 0 < p → p < 1 → (selfInfo (1 - p) > selfInfo p ↔ 1 / 2 < p)) ∧
    (∀ p : ℝ, 0 < p → p < 1 → (selfInfo (1 - p) > 3 * selfInfo p ↔ 1 - p < p ^ 3)) ∧
    (selfInfo (1 - (7 / 10 : ℝ)) > 3 * selfInfo (7 / 10 : ℝ)) ∧
    (selfInfo (1 - (3 / 5 : ℝ)) < 3 * selfInfo (3 / 5 : ℝ)) := by
  have h1 : ∀ p : ℝ, 0 < p → p < 1 → (selfInfo (1 - p) > selfInfo p ↔ 1 / 2 < p) := by
    intro p hp0 hp1
    unfold selfInfo
    have h1p : 0 < 1 - p := by linarith
    constructor
    · intro h
      have hlog : Real.log (1 - p) < Real.log p := by linarith
      have hlt := (Real.log_lt_log_iff h1p hp0).mp hlog
      linarith
    · intro h
      have hlt : 1 - p < p := by linarith
      have hlog := Real.log_lt_log h1p hlt
      linarith
  have h3 : ∀ p : ℝ, 0 < p → p < 1 → (selfInfo (1 - p) > 3 * selfInfo p ↔ 1 - p < p ^ 3) := by
    intro p hp0 hp1
    unfold selfInfo
    have h1p : 0 < 1 - p := by linarith
    have hp3 : 0 < p ^ 3 := pow_pos hp0 3
    have hlog3 : 3 * Real.log p = Real.log (p ^ 3) := by
      rw [Real.log_pow]; norm_num
    constructor
    · intro h
      have hlog : Real.log (1 - p) < Real.log (p ^ 3) := by linarith
      exact (Real.log_lt_log_iff h1p hp3).mp hlog
    · intro h
      have hlog := Real.log_lt_log h1p h
      linarith
  refine ⟨h1, h3, ?_, ?_⟩
  · -- p = 0.7: 1 - 0.7 = 0.3 < 0.343 = 0.7³
    exact (h3 (7 / 10) (by norm_num) (by norm_num)).mpr (by norm_num)
  · -- p = 0.6: 1 - 0.6 = 0.4 > 0.216 = 0.6³，故反方向严格成立！
    unfold selfInfo
    have hlog3 : 3 * Real.log (3 / 5 : ℝ) = Real.log ((3 / 5 : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    have hlt : (3 / 5 : ℝ) ^ 3 < 1 - (3 / 5 : ℝ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hlt
    linarith

/-- 定理 5.5(b)（离散均匀假设空间支撑集剪枝的精确先验熵压缩定理）：
    从 N 条等概率假设中证伪排除 m 条（0 < m < N），后验均匀分布相对先验的香农熵净压缩量精确等于
    ΔS = H_prior - H_post = -ln(1 - m/N) > 0。 -/
theorem support_pruning_exact_entropy_drop (N m : ℕ) (hm : 0 < m) (hlt : m < N) :
    let H_prior := Real.log (N : ℝ)
    let H_post := Real.log ((N - m : ℕ) : ℝ)
    H_prior - H_post = -Real.log (1 - (m : ℝ) / (N : ℝ)) ∧
    0 < H_prior - H_post := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - m)
  have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hlt)
  have hfrac : 1 - (m : ℝ) / (N : ℝ) = ((N - m : ℕ) : ℝ) / (N : ℝ) := by
    rw [hcast]; field_simp [ne_of_gt hN_pos]
  constructor
  · rw [hfrac, Real.log_div (ne_of_gt hNm_pos) (ne_of_gt hN_pos)]
    ring
  · have hlt_real : ((N - m : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N - m < N)
    have hlog := Real.log_lt_log hNm_pos hlt_real
    linarith

-- ============================================================================
-- § 6. Kramers 势垒逃逸极限 + 内部最优探索率定理 + 拆穿“恰好 10%”（5.3.4.2）
-- ============================================================================

/-- 定理 5.6(a)（Kramers 势垒逃逸率极限与序结态死锁）：
    对势垒高度 ΔU > 0、前因子 A > 0，当探索扩散强度 D → 0⁺ 时，Kramers 逃逸率
    r(D) = A exp(-ΔU / D) 严格趋近于 0（序结态锁死）；而对任意 D > 0，逃逸率严格为正。 -/
theorem kramers_escape_vanishes_at_zero (A dU : ℝ) (hA : 0 < A) (hdU : 0 < dU) :
    Tendsto (fun D : ℝ => A * Real.exp (-dU / D)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∀ D : ℝ, 0 < D → 0 < A * Real.exp (-dU / D)) := by
  constructor
  · -- 当 D → 0⁺ 时，D⁻¹ → +∞，故 -dU / D = (-dU) * D⁻¹ → -∞，exp(-dU/D) → 0
    have hinv : Tendsto (fun D : ℝ => D⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_zero_atTop
    have hneg : Tendsto (fun D : ℝ => (-dU) * D⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) hinv
    have hexp : Tendsto (fun D : ℝ => Real.exp ((-dU) * D⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hmul : Tendsto (fun D : ℝ => A * Real.exp ((-dU) * D⁻¹))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A * 0)) := hexp.const_mul A
    have heq : (fun D : ℝ => A * Real.exp ((-dU) * D⁻¹)) = (fun D : ℝ => A * Real.exp (-dU / D)) := by
      funext D; rw [div_eq_mul_inv]
    rw [heq, mul_zero] at hmul
    exact hmul
  · intro D _
    exact mul_pos hA (Real.exp_pos _)

/-- 定理 5.6(b)（利用—探索双尺度内部最优探索率定理 & “10%”参数化审计）：
    考虑长期生存-复利对数目标泛函 L(ε) = α ln(1 - ε) + β ln(ε)（α > 0 为当下稳态利用权重，
    β > 0 为跨周期探索/势垒逃逸权重，ε ∈ (0, 1) 为混沌探索比例）：
    (1) 全局唯一极大值严格落在开区间内部 ε* = β / (α + β) ∈ (0, 1)（既非 0% 序结死锁，亦非 100% 弥散空转）；
    (2) 对任意 ε ∈ (0, 1)，恒有 L(ε) ≤ L(ε*)，且等号成立当且仅当 ε = ε*；
    (3) **科学审计推论**：ε* 恰好等于 10%（1/10）当且仅当 α = 9β！
        即“存在严格非零内部探索储备 ε* ∈ (0,1)”是 Layer A 数学定理，
        而具体比例“10%”是依赖于环境波动/利用权重比 β/α 的 Layer B 经验参数。 -/
theorem interior_optimal_exploration_rate_and_ten_percent_audit
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : 0 < beta) :
    let L (eps : ℝ) := alpha * Real.log (1 - eps) + beta * Real.log eps
    let eps_star := beta / (alpha + beta)
    (0 < eps_star ∧ eps_star < 1) ∧
    (∀ eps : ℝ, 0 < eps → eps < 1 → L eps ≤ L eps_star) ∧
    (∀ eps : ℝ, 0 < eps → eps < 1 → (L eps = L eps_star ↔ eps = eps_star)) ∧
    (eps_star = 1 / 10 ↔ alpha = 9 * beta) := by
  dsimp only
  set eps_star := beta / (alpha + beta)
  have hab : 0 < alpha + beta := by linarith
  have hstar0 : 0 < eps_star := div_pos hb hab
  have hstar1 : eps_star < 1 := (div_lt_one hab).mpr (by linarith)
  have h1star : 1 - eps_star = alpha / (alpha + beta) := by
    simp only [eps_star]; field_simp [ne_of_gt hab]
  have h1star_pos : 0 < 1 - eps_star := by linarith
  -- 核心不等式：用 log u ≤ u - 1 一步证出全局最优
  have hdiff_le : ∀ eps : ℝ, 0 < eps → eps < 1 →
      (alpha * Real.log (1 - eps) + beta * Real.log eps) -
      (alpha * Real.log (1 - eps_star) + beta * Real.log eps_star) ≤ 0 := by
    intro eps he0 he1
    have h1e : 0 < 1 - eps := by linarith
    have hrewrite :
        (alpha * Real.log (1 - eps) + beta * Real.log eps) -
        (alpha * Real.log (1 - eps_star) + beta * Real.log eps_star) =
        alpha * Real.log ((1 - eps) / (1 - eps_star)) + beta * Real.log (eps / eps_star) := by
      rw [Real.log_div (ne_of_gt h1e) (ne_of_gt h1star_pos),
          Real.log_div (ne_of_gt he0) (ne_of_gt hstar0)]
      ring
    rw [hrewrite]
    have hlog1 : Real.log ((1 - eps) / (1 - eps_star)) ≤ (1 - eps) / (1 - eps_star) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1e h1star_pos)
    have hlog2 : Real.log (eps / eps_star) ≤ eps / eps_star - 1 :=
      Real.log_le_sub_one_of_pos (div_pos he0 hstar0)
    have hsum0 : alpha * ((1 - eps) / (1 - eps_star) - 1) + beta * (eps / eps_star - 1) = 0 := by
      rw [h1star]
      simp only [eps_star]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hab]
      ring
    nlinarith
  refine ⟨⟨hstar0, hstar1⟩, ?_, ?_, ?_⟩
  · intro eps he0 he1
    linarith [hdiff_le eps he0 he1]
  · intro eps he0 he1
    constructor
    · intro heq
      by_contra hne
      have h1e : 0 < 1 - eps := by linarith
      have hrat_ne : eps / eps_star ≠ 1 := by
        intro h1; exact hne ((div_eq_one_iff_eq (ne_of_gt hstar0)).mp h1)
      have hlog1 : Real.log ((1 - eps) / (1 - eps_star)) ≤ (1 - eps) / (1 - eps_star) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1e h1star_pos)
      have hlog2 : Real.log (eps / eps_star) < eps / eps_star - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos he0 hstar0) hrat_ne
      have hsum0 : alpha * ((1 - eps) / (1 - eps_star) - 1) + beta * (eps / eps_star - 1) = 0 := by
        rw [h1star]; simp only [eps_star]
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hab]; ring
      have hrewrite :
          (alpha * Real.log (1 - eps) + beta * Real.log eps) -
          (alpha * Real.log (1 - eps_star) + beta * Real.log eps_star) =
          alpha * Real.log ((1 - eps) / (1 - eps_star)) + beta * Real.log (eps / eps_star) := by
        rw [Real.log_div (ne_of_gt h1e) (ne_of_gt h1star_pos),
            Real.log_div (ne_of_gt he0) (ne_of_gt hstar0)]
        ring
      have hstrict : alpha * Real.log ((1 - eps) / (1 - eps_star)) + beta * Real.log (eps / eps_star) < 0 := by
        nlinarith
      linarith
    · intro h; subst h; rfl
  · simp only [eps_star]
    rw [div_eq_div_iff (ne_of_gt hab) (by norm_num : (10 : ℝ) ≠ 0)]
    constructor <;> intro h <;> linarith

end ProbabilityCloudStrict.Ch5
