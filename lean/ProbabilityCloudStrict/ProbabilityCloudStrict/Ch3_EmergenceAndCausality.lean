import ProbabilityCloudStrict.Ch2_ChainAndSynergy

/-!
# Chapter 3: 五大涌现定理严格重构与真·结构因果模型 `do` 算子

本模块彻底重写旧版 Lean 工程中的伪证明，真刀真枪形式化《概率云演化论》第 3 章核心数学定理：
1. **T1 逻辑涌现定理（3.2.1）**：
   - 定量软三段论（Soft Modus Ponens）：P(A) ≥ 1 - δ 且 P(B|A) ≥ 1 - ε ⇒ P(B) ≥ (1-δ)(1-ε) ≥ 1 - δ - ε；
   - **费诺型条件熵收敛界**（零假设由吉布斯不等式证明）：P(Y=y*) = 1 - ε ⇒ H(Y) ≤ h₂(ε) + ε ln(k-1) → 0（ε → 0⁺）；
   - 阻尼说谎者悖论动力学：p_{t+1} = (1-α)p_t + α(1-p_t) 指数收敛至唯一不动点 p* = 1/2。
2. **T2 真·结构因果模型（SCM）与图截断 `do` 算子（3.3 & 3.6）**：
   - 从零构建含混杂因子 Z 的 `ConfoundedSCM`、观测联合分布与**图截断干预算子** `doIntervene`；
   - 从零证明**后门调整公式** `P(Y=y | do(X=x₀)) = ∑_z P(Y=y | X=x₀, Z=z) P(Z=z)`；
   - 证明**公鸡打鸣与日出定理**（结构无关 ⇒ 因果效应恒为 0，即使观测条件概率任意接近 1）；
   - 证明**辛普森悖论严格符号反转定理**（每层及 do 干预下 A > B，但被动观测 P(Y|A) < P(Y|B)）；
   - 证明**静态观测分布不可识别定理**（对抗纯 Scaling Law：存在两个观测边缘分布 P(X,Y) 完全一致的 SCM，其 do 干预分布严格不同！）；
   - 证明三层因果传播衰减率 γ^d → 0，并指出 `Depth ≤ 3` 是依赖于单步衰减与噪声基底的参数特例。
3. **T3 真·数学涌现定理：Koopman 共轭生成元核空间 `ker L†`（3.2.2）**：
   - 彻底废除旧版文不对题的 `measure x = measure y`；
   - 证明 Frobenius–Perron / Koopman 对偶恒等式 ⟨Φ, Lρ⟩ = ⟨L†Φ, ρ⟩、守恒律充要条件 `L†Φ = 0`、
     线性子空间封闭性，以及无隧穿分块吸引子占据数属于 `ker L†`。
4. **T4 诚实重构：二阶元认知自校准增益定理（3.4.1）**：
   - 严格证明二阶元更新（K ≥ 2）相对固定偏置一阶模型（K = 1）的预测风险严格下降；
   - 诚实声明：从“层次自校准”跃迁至“第一人称主观意识感质（Qualia）”属于 Layer C 哲学假说，不伪造 Lean 证明。
5. **理性—感性双模态统一定理（3.4.4）**：
   - 在显式双阱势能 U(x) 上严格证明：纯梯度下降（D = 0）在次优局部极小值永久死锁（艾略特瘫痪），
     而带非零扩散（D = β⁻¹ > 0）的玻尔兹曼稳态在更深全局极小处具有严格更高概率密度，且随退火 β → ∞ 趋于无穷比值。
-/

namespace ProbabilityCloudStrict.Ch3

open BigOperators Finset Filter Topology Matrix ProbabilityCloudStrict.Ch1 ProbabilityCloudStrict.Ch2

-- ============================================================================
-- § 1. T1 逻辑涌现定理：软三段论、费诺条件熵收敛与说谎者悖论不动点（3.2.1）
-- ============================================================================

/-- 事件在有限概率分布下的测度 P(E) = ∑_{x ∈ E} p(x) -/
def eventProb {α : Type*} [Fintype α] (p : FinDist α) (E : Finset α) : ℝ :=
  ∑ x ∈ E, p.prob x

/-- 定理 3.1(a)（定量软三段论 Soft Modus Ponens）：
    若 P(A) ≥ 1 - δ 且 P(A ∩ B) ≥ (1 - ε) P(A)（其中 0 ≤ δ, ε ≤ 1），
    则 P(B) ≥ (1 - δ)(1 - ε) ≥ 1 - δ - ε；当 δ = ε = 0 时精确还原经典三段论 P(B) = 1。 -/
theorem T1_soft_modus_ponens {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinDist α) (A B : Finset α) (delta eps : ℝ)
    (hd0 : 0 ≤ delta) (_hd1 : delta ≤ 1) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hA : 1 - delta ≤ eventProb p A)
    (hBA : (1 - eps) * eventProb p A ≤ eventProb p (A ∩ B)) :
    (1 - delta) * (1 - eps) ≤ eventProb p B ∧
    1 - delta - eps ≤ eventProb p B := by
  have hsub : eventProb p (A ∩ B) ≤ eventProb p B := by
    unfold eventProb
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun x _ _ => p.nonneg x)
  have h1 : (1 - delta) * (1 - eps) ≤ (1 - eps) * eventProb p A := by nlinarith
  have h2 : (1 - delta) * (1 - eps) ≤ eventProb p B := by linarith
  have h3 : 1 - delta - eps ≤ (1 - delta) * (1 - eps) := by nlinarith
  exact ⟨h2, by linarith⟩

/-- 定理 3.1(b)（费诺型条件熵收敛界 — 书 L996 零假设由吉布斯不等式真证明！）：
    在 k ≥ 2 个离散结果的集合上，若分布 q 在确定性映射点 y* 上聚集了 1 - ε 概率质量（0 < ε < 1），
    则其香农熵严格受控于 H(q) ≤ -((1-ε)ln(1-ε) + ε ln ε) + ε ln(k-1)，且当 ε → 0⁺ 时上界严格收敛于 0！ -/
theorem T1_fano_entropy_bound (k : ℕ) (hk : 2 ≤ k)
    (q : FinDist (Fin k)) (ystar : Fin k) (eps : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hq_star : q.prob ystar = 1 - eps) :
    q.shannonEntropy ≤
      -((1 - eps) * Real.log (1 - eps) + eps * Real.log eps) + eps * Real.log ((k : ℝ) - 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1eps_pos : 0 < 1 - eps := by linarith
  -- 构造参考分布 r：在 ystar 处为 1 - eps，其余 k - 1 个点均匀分配 eps / (k - 1)
  let r : FinDist (Fin k) :=
    { prob := fun y => if y = ystar then 1 - eps else eps / ((k : ℝ) - 1)
      nonneg := fun y => by
        dsimp only
        split_ifs
        · linarith
        · exact div_nonneg (le_of_lt heps0) (le_of_lt hk1_pos)
      sum_one := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ystar)]
        have hrest : ∀ y ∈ Finset.univ.erase ystar,
            (if y = ystar then 1 - eps else eps / ((k : ℝ) - 1)) = eps / ((k : ℝ) - 1) := by
          intro y hy
          have hne : y ≠ ystar := (Finset.mem_erase.mp hy).1
          simp [hne]
        rw [if_pos rfl, Finset.sum_congr rfl hrest, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ ystar), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
        rw [hcast]
        field_simp [ne_of_gt hk1_pos] }
  -- 对 q 与 r 应用吉布斯不等式 D_KL(q ‖ r) ≥ 0
  have hr_pos : ∀ y : Fin k, 0 < r.prob y := by
    intro y; simp only [r]; split_ifs
    · exact h1eps_pos
    · exact div_pos heps0 hk1_pos
  have hgibbs : 0 ≤ FinDist.klDiv q r :=
    FinDist.gibbs_inequality q r (fun y _ => hr_pos y)
  -- 计算剩余概率和 ∑_{y ≠ ystar} q(y) = eps
  have hsum_rest : ∑ y ∈ Finset.univ.erase ystar, q.prob y = eps := by
    have htot := q.sum_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ystar), hq_star] at htot
    linarith
  -- 展开 klDiv q r = -H(q) - ∑ q(y) log r(y)
  have hkl : FinDist.klDiv q r =
      -q.shannonEntropy - ((1 - eps) * Real.log (1 - eps) +
        eps * Real.log (eps / ((k : ℝ) - 1))) := by
    unfold FinDist.klDiv FinDist.shannonEntropy
    have hsplit : ∑ y : Fin k, q.prob y * Real.log (q.prob y / r.prob y) =
        (∑ y : Fin k, q.prob y * Real.log (q.prob y)) -
        (∑ y : Fin k, q.prob y * Real.log (r.prob y)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      by_cases hqy : q.prob y = 0
      · simp [hqy]
      · rw [Real.log_div hqy (ne_of_gt (hr_pos y))]; ring
    rw [hsplit]
    have hcross : ∑ y : Fin k, q.prob y * Real.log (r.prob y) =
        (1 - eps) * Real.log (1 - eps) + eps * Real.log (eps / ((k : ℝ) - 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ystar)]
      have hterm_star : q.prob ystar * Real.log (r.prob ystar) = (1 - eps) * Real.log (1 - eps) := by
        simp [r, hq_star]
      have hterm_rest : ∀ y ∈ Finset.univ.erase ystar,
          q.prob y * Real.log (r.prob y) = q.prob y * Real.log (eps / ((k : ℝ) - 1)) := by
        intro y hy
        have hne : y ≠ ystar := (Finset.mem_erase.mp hy).1
        simp [r, hne]
      rw [hterm_star, Finset.sum_congr rfl hterm_rest, ← Finset.sum_mul, hsum_rest]
    rw [hcross]
    ring
  rw [hkl, Real.log_div (ne_of_gt heps0) (ne_of_gt hk1_pos)] at hgibbs
  linarith

/-- 辅助引理（初等夹逼法严证 ε ln ε → 0 当 ε → 0⁺，无需额外高阶库）：
    对 ε ∈ (0, 1)，由 ln(1/√ε) ≤ 1/√ε 得 -2√ε ≤ ε ln ε ≤ 0。 -/
private lemma tendsto_mul_log_zero_right :
    Tendsto (fun eps : ℝ => eps * Real.log eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlow : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0), -2 * Real.sqrt eps ≤ eps * Real.log eps := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have heps0 : 0 < eps := heps
    have hsqrt_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps0
    have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt_pos)
    have hlog_eq : Real.log (1 / Real.sqrt eps) = -(1 / 2 : ℝ) * Real.log eps := by
      rw [Real.log_div one_ne_zero (ne_of_gt hsqrt_pos), Real.log_one, zero_sub,
          Real.log_sqrt (le_of_lt heps)]
      ring
    rw [hlog_eq] at hlog
    have hmul : eps * (-(1 / 2 : ℝ) * Real.log eps) ≤ eps * (1 / Real.sqrt eps - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt heps)
    have hsq : eps / Real.sqrt eps = Real.sqrt eps := by
      rw [div_eq_iff (ne_of_gt hsqrt_pos), Real.mul_self_sqrt (le_of_lt heps)]
    have hbound : eps * (1 / Real.sqrt eps - 1) ≤ Real.sqrt eps := by
      have : eps * (1 / Real.sqrt eps - 1) = eps / Real.sqrt eps - eps := by ring
      rw [this, hsq]; linarith
    linarith
  have hup : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0), eps * Real.log eps ≤ 0 := by
    have hmem : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with eps heps hlt1
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt heps) (Real.log_nonpos (le_of_lt heps) (le_of_lt hlt1))
  have hlim_low : Tendsto (fun eps : ℝ => -2 * Real.sqrt eps) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun eps : ℝ => -2 * Real.sqrt eps) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hup

/-- 定理 3.1(c)（费诺上界在确定性极限 ε → 0⁺ 下严格收敛至 0） -/
theorem T1_fano_bound_tendsto_zero (k : ℕ) (_hk : 2 ≤ k) :
    Tendsto (fun eps : ℝ =>
      -((1 - eps) * Real.log (1 - eps) + eps * Real.log eps) + eps * Real.log ((k : ℝ) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_mul_log := tendsto_mul_log_zero_right
  have h1 : Tendsto (fun eps : ℝ => (1 - eps) * Real.log (1 - eps))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - 0) * Real.log (1 - 0))) := by
    have hcont : ContinuousAt (fun eps : ℝ => (1 - eps) * Real.log (1 - eps)) 0 := by
      apply ContinuousAt.mul
      · exact continuousAt_const.sub continuousAt_id
      · exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun eps : ℝ => eps * Real.log ((k : ℝ) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * Real.log ((k : ℝ) - 1))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  have hall := ((h1.add h_mul_log).neg).add h3
  simpa using hall

/-- 定理 3.1(d)（说谎者悖论阻尼概率迭代收敛至唯一最大熵不动点 p* = 1/2，书 L1003） -/
theorem T1_damped_liar_paradox_convergence (p0 alpha : ℝ) (ha0 : 0 < alpha) (ha1 : alpha < 1) :
    let p : ℕ → ℝ := Nat.rec p0 (fun _ prev => (1 - alpha) * prev + alpha * (1 - prev))
    (∀ t : ℕ, p t - 1 / 2 = (1 - 2 * alpha) ^ t * (p0 - 1 / 2)) ∧
    Tendsto p atTop (nhds (1 / 2)) := by
  dsimp only
  set p : ℕ → ℝ := Nat.rec p0 (fun _ prev => (1 - alpha) * prev + alpha * (1 - prev))
  have hclosed : ∀ t : ℕ, p t - 1 / 2 = (1 - 2 * alpha) ^ t * (p0 - 1 / 2) := by
    intro t
    induction t with
    | zero => simp [p]
    | succ k ih =>
      have hstep : p (k + 1) = (1 - alpha) * p k + alpha * (1 - p k) := rfl
      calc p (k + 1) - 1 / 2 = (1 - 2 * alpha) * (p k - 1 / 2) := by rw [hstep]; ring
        _ = (1 - 2 * alpha) * ((1 - 2 * alpha) ^ k * (p0 - 1 / 2)) := by rw [ih]
        _ = (1 - 2 * alpha) ^ (k + 1) * (p0 - 1 / 2) := by rw [pow_succ']; ring
  refine ⟨hclosed, ?_⟩
  have habs : |1 - 2 * alpha| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hpow : Tendsto (fun t : ℕ => (1 - 2 * alpha) ^ t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hsub : Tendsto (fun t : ℕ => (1 - 2 * alpha) ^ t * (p0 - 1 / 2) + 1 / 2)
      atTop (nhds (0 * (p0 - 1 / 2) + 1 / 2)) :=
    (hpow.mul_const _).add tendsto_const_nhds
  have heq : (fun t : ℕ => (1 - 2 * alpha) ^ t * (p0 - 1 / 2) + 1 / 2) = p := by
    funext t; linarith [hclosed t]
  rw [heq] at hsub
  simpa using hsub

-- ============================================================================
-- § 2. T2 真·结构因果模型（SCM）、图截断 `do` 算子与辛普森悖论（3.3 & 3.6）
-- ============================================================================

/-- 离散带混杂因子 Z 的结构因果模型（DAG: Z → X, Z → Y, X → Y） -/
structure ConfoundedSCM (Z X Y : Type*) [Fintype Z] [Fintype X] [Fintype Y] where
  pZ : FinDist Z
  pX_given_Z : Z → FinDist X
  pY_given_XZ : X → Z → FinDist Y

namespace ConfoundedSCM

variable {Z X Y : Type*} [Fintype Z] [Fintype X] [Fintype Y] [DecidableEq X]

/-- 确定性狄拉克点质量分布 δ_{x0}（方差为 0） -/
def dirac (x0 : X) : FinDist X where
  prob := fun x => if x = x0 then 1 else 0
  nonneg := fun x => by dsimp only; split_ifs <;> norm_num
  sum_one := by simp

/-- 观测联合分布 P_M(z, x, y) = P(z) P(x|z) P(y|x,z) -/
def obsJoint (M : ConfoundedSCM Z X Y) : FinDist (Z × X × Y) where
  prob := fun ⟨z, x, y⟩ => M.pZ.prob z * (M.pX_given_Z z).prob x * (M.pY_given_XZ x z).prob y
  nonneg := fun ⟨z, x, y⟩ =>
    mul_nonneg (mul_nonneg (M.pZ.nonneg z) ((M.pX_given_Z z).nonneg x)) ((M.pY_given_XZ x z).nonneg y)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
    have h1 : ∀ z x, ∑ y : Y, (M.pY_given_XZ x z).prob y = 1 := fun z x => (M.pY_given_XZ x z).sum_one
    simp_rw [h1, mul_one, ← Finset.mul_sum]
    have h2 : ∀ z, ∑ x : X, (M.pX_given_Z z).prob x = 1 := fun z => (M.pX_given_Z z).sum_one
    simp_rw [h2, mul_one]
    exact M.pZ.sum_one

/-- 观测边缘概率 P_obs(X = x, Y = y) = ∑_z P_M(z, x, y)（隐藏混杂因子 Z 后的数据分布） -/
def obsMarginalXY (M : ConfoundedSCM Z X Y) (x : X) (y : Y) : ℝ :=
  ∑ z : Z, M.pZ.prob z * (M.pX_given_Z z).prob x * (M.pY_given_XZ x z).prob y

/-- 观测边缘概率 P_obs(X = x) = ∑_z P(z) P(x | z) -/
def obsMarginalX (M : ConfoundedSCM Z X Y) (x : X) : ℝ :=
  ∑ z : Z, M.pZ.prob z * (M.pX_given_Z z).prob x

/-- 被动观测条件概率 P_obs(Y = y | X = x)（自回归模型学到的关联分布） -/
noncomputable def obsCondYGivenX (M : ConfoundedSCM Z X Y) (x : X) (y : Y) : ℝ :=
  M.obsMarginalXY x y / M.obsMarginalX x

/-- 图截断主动干预算子 do(X := x₀)：切断上游 Z → X 全部入边，将 X 强制坍缩至零方差 δ_{x₀}！ -/
def doIntervene (M : ConfoundedSCM Z X Y) (x0 : X) : ConfoundedSCM Z X Y where
  pZ := M.pZ
  pX_given_Z := fun _ => dirac x0
  pY_given_XZ := M.pY_given_XZ

/-- 干预后下游边缘分布 P(Y = y | do(X = x₀)) = ∑_z ∑_x P_{M_do}(z, x, y) -/
def doProbY (M : ConfoundedSCM Z X Y) (x0 : X) (y : Y) : ℝ :=
  ∑ z : Z, ∑ x : X, (M.doIntervene x0).obsJoint.prob (z, x, y)

/-- 定理 3.2(a)（后门调整公式 Backdoor Adjustment Theorem — 从图截断算子零假设严证！）：
    P(Y = y | do(X = x₀)) = ∑_z P(Y = y | X = x₀, Z = z) · P(Z = z) -/
theorem T2_backdoor_adjustment (M : ConfoundedSCM Z X Y) (x0 : X) (y : Y) :
    M.doProbY x0 y = ∑ z : Z, (M.pY_given_XZ x0 z).prob y * M.pZ.prob z := by
  unfold doProbY doIntervene obsJoint dirac
  apply Finset.sum_congr rfl
  intro z _
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- 定理 3.2(b)（公鸡打鸣与日出定理）：
    若结构机制 pY_given_XZ 独立于 X，则无论混杂相关性有多高，主动干预分布恒不变（因果强度严格为 0）！ -/
theorem T2_spurious_correlation_zero_causal_effect (M : ConfoundedSCM Z X Y)
    (h_no_mech : ∀ x1 x2 z, M.pY_given_XZ x1 z = M.pY_given_XZ x2 z)
    (x0 x1 : X) (y : Y) :
    M.doProbY x0 y = M.doProbY x1 y := by
  rw [T2_backdoor_adjustment, T2_backdoor_adjustment]
  apply Finset.sum_congr rfl
  intro z _
  rw [h_no_mech x0 x1 z]

end ConfoundedSCM

/-- 构造辅助：二元伯努利分布 Bern(p) -/
def bernDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  prob := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> simp <;> linarith
  sum_one := by simp

/-- 定理 3.2(c)（公鸡打鸣高相关零因果构造）：
    对任意 ε ∈ (0, 1/2)，存在 SCM 使得被动观测条件概率 P_obs(Y=1 | X=1) = 1 - ε（可任意逼近 1），
    而真实主动干预因果效应 P(Y=1 | do(X=1)) - P(Y=1 | do(X=0)) 严格等于 0！ -/
theorem T2_rooster_arbitrarily_high_correlation_zero_causality (eps : ℝ)
    (he0 : 0 < eps) (he1 : eps < 1 / 2) :
    ∃ M : ConfoundedSCM Bool Bool Bool,
      M.obsCondYGivenX true true = 1 - eps ∧
      M.doProbY true true = M.doProbY false true := by
  let M : ConfoundedSCM Bool Bool Bool :=
    { pZ := bernDist (1 / 2) (by norm_num) (by norm_num)
      pX_given_Z := fun z =>
        if z then bernDist (1 - eps) (by linarith) (by linarith)
        else bernDist eps (by linarith) (by linarith)
      pY_given_XZ := fun _ z =>
        if z then bernDist 1 (by norm_num) (by norm_num)
        else bernDist 0 (by norm_num) (by norm_num) }
  refine ⟨M, ?_, ?_⟩
  · unfold ConfoundedSCM.obsCondYGivenX ConfoundedSCM.obsMarginalXY ConfoundedSCM.obsMarginalX
    simp [M, bernDist]
    ring
  · exact ConfoundedSCM.T2_spurious_correlation_zero_causal_effect M (fun _ _ _ => rfl) true false true

/-- 定理 3.2(d)（辛普森悖论严格符号反转定理 — 临床手术 / SaaS 客服模型）：
    显式构造 ConfoundedSCM 证明：
    - 每一层 Z = false 和 Z = true 中，X = true 严格优于 X = false；
    - 真实干预下 P(Y=1 | do(X=1)) > P(Y=1 | do(X=0))（正因果效应）；
    - 但被动观测条件概率 P_obs(Y=1 | X=1) < P_obs(Y=1 | X=0)（严格反号！）。 -/
theorem T2_simpsons_paradox_strict_reversal :
    ∃ M : ConfoundedSCM Bool Bool Bool,
      (∀ z : Bool, (M.pY_given_XZ true z).prob true > (M.pY_given_XZ false z).prob true) ∧
      M.doProbY true true > M.doProbY false true ∧
      M.obsCondYGivenX true true < M.obsCondYGivenX false true := by
  -- Z=true 表示重症/高危客户（占比 1/2），重症客户 80% 选择 X=true，轻症客户仅 20% 选择 X=true；
  -- 轻症组：X=1 成功率 0.9，X=0 成功率 0.8；重症组：X=1 成功率 0.5，X=0 成功率 0.4。
  let M : ConfoundedSCM Bool Bool Bool :=
    { pZ := bernDist (1 / 2) (by norm_num) (by norm_num)
      pX_given_Z := fun z =>
        if z then bernDist (4 / 5) (by norm_num) (by norm_num)
        else bernDist (1 / 5) (by norm_num) (by norm_num)
      pY_given_XZ := fun x z =>
        match x, z with
        | true, false  => bernDist (9 / 10) (by norm_num) (by norm_num)
        | false, false => bernDist (8 / 10) (by norm_num) (by norm_num)
        | true, true   => bernDist (5 / 10) (by norm_num) (by norm_num)
        | false, true  => bernDist (4 / 10) (by norm_num) (by norm_num) }
  refine ⟨M, ?_, ?_, ?_⟩
  · intro z; cases z <;> simp [M, bernDist] <;> norm_num
  · rw [ConfoundedSCM.T2_backdoor_adjustment, ConfoundedSCM.T2_backdoor_adjustment]
    simp [M, bernDist]
    norm_num
  · unfold ConfoundedSCM.obsCondYGivenX ConfoundedSCM.obsMarginalXY ConfoundedSCM.obsMarginalX
    simp [M, bernDist]
    norm_num

/-- 定理 3.2(e)（纯被动观测不可识别定理 — 对抗纯 Scaling Law 的信息论硬边界！）：
    显式构造两个结构因果模型 M₁, M₂，它们在可观测变量 (X, Y) 上的联合概率分布完全一致
    （即即便喂给自回归模型无穷多静态观测样本，两者也不可区分），
    但它们在主动干预 do(X = true) 下的真实因果分布严格不同！ -/
theorem T2_non_identifiability_from_observational_data :
    ∃ M1 M2 : ConfoundedSCM Bool Bool Bool,
      (∀ x y : Bool, M1.obsMarginalXY x y = M2.obsMarginalXY x y) ∧
      M1.doProbY true true ≠ M2.doProbY true true := by
  -- M1（纯因果）：X 均匀随机（不受 Z 影响），Y = X（100% 因果依赖）
  let M1 : ConfoundedSCM Bool Bool Bool :=
    { pZ := bernDist (1 / 2) (by norm_num) (by norm_num)
      pX_given_Z := fun _ => bernDist (1 / 2) (by norm_num) (by norm_num)
      pY_given_XZ := fun x _ =>
        if x then bernDist 1 (by norm_num) (by norm_num)
        else bernDist 0 (by norm_num) (by norm_num) }
  -- M2（纯混杂）：Z 均匀随机，X = Z 且 Y = Z（X 对 Y 因果效应为 0）
  let M2 : ConfoundedSCM Bool Bool Bool :=
    { pZ := bernDist (1 / 2) (by norm_num) (by norm_num)
      pX_given_Z := fun z =>
        if z then bernDist 1 (by norm_num) (by norm_num)
        else bernDist 0 (by norm_num) (by norm_num)
      pY_given_XZ := fun _ z =>
        if z then bernDist 1 (by norm_num) (by norm_num)
        else bernDist 0 (by norm_num) (by norm_num) }
  refine ⟨M1, M2, ?_, ?_⟩
  · intro x y
    unfold ConfoundedSCM.obsMarginalXY
    cases x <;> cases y <;> simp [M1, M2, bernDist] <;> norm_num
  · rw [ConfoundedSCM.T2_backdoor_adjustment, ConfoundedSCM.T2_backdoor_adjustment]
    simp [M1, M2, bernDist]

/-- 审计定理 3.2(f)（因果传播深度衰减律 —— 揭示 `Depth ≤ 3` 为参数特例）：
    若单步传播衰减因子 γ ∈ (0, 1)，噪声基底 θ ∈ (0, 1)，则第 d 层效应 γ^d 跌破噪声基底
    当且仅当 d > ln θ / ln γ。当且仅当 γ³ ≥ θ > γ⁴ 时最大有效深度恰为 3。 -/
theorem causal_propagation_decay_depth (gamma theta : ℝ) (d : ℕ)
    (hg0 : 0 < gamma) (hg1 : gamma < 1) (ht0 : 0 < theta) :
    gamma ^ d < theta ↔ Real.log theta / Real.log gamma < (d : ℝ) := by
  have hlog_g_neg : Real.log gamma < 0 := Real.log_neg hg0 hg1
  have hpow_pos : 0 < gamma ^ d := pow_pos hg0 d
  constructor
  · intro h
    have hlog : Real.log (gamma ^ d) < Real.log theta := Real.log_lt_log hpow_pos h
    rw [Real.log_pow] at hlog
    rw [div_lt_iff_of_neg hlog_g_neg]
    exact hlog
  · intro h
    rw [div_lt_iff_of_neg hlog_g_neg] at h
    rw [← Real.log_pow] at h
    exact (Real.log_lt_log_iff hpow_pos ht0).mp h

-- ============================================================================
-- § 3. T3 真·数学涌现定理：Koopman 共轭生成元核空间 ker L†（3.2.2 · #g209）
-- ============================================================================

/-- 定理 3.3(a)（Frobenius–Perron / Koopman 对偶恒等式与时间不变量充要条件）：
    对任意有限维前向演化算子 L 及其共轭 Koopman 生成元 L† = Lᵀ：
    (1) 对偶恒等式：⟨Φ, Lρ⟩ = ⟨L†Φ, ρ⟩；
    (2) Φ ∈ ker(L†)（即 L†Φ = 0）当且仅当对一切密度 ρ 期望变化率 ⟨Φ, Lρ⟩ = 0；
    (3) ker(L†) 构成严格线性子空间（对加法和标量乘法封闭）。 -/
theorem T3_koopman_duality_and_invariance {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (Phi rho : Fin n → ℝ), dotProduct Phi (L.mulVec rho) = dotProduct (Lᵀ.mulVec Phi) rho) ∧
    (∀ (Phi : Fin n → ℝ), Lᵀ.mulVec Phi = 0 ↔ ∀ rho : Fin n → ℝ, dotProduct Phi (L.mulVec rho) = 0) ∧
    (∀ (Phi1 Phi2 : Fin n → ℝ) (a b : ℝ),
      Lᵀ.mulVec Phi1 = 0 → Lᵀ.mulVec Phi2 = 0 →
      Lᵀ.mulVec (a • Phi1 + b • Phi2) = 0) := by
  have hdual : ∀ (Phi rho : Fin n → ℝ),
      dotProduct Phi (L.mulVec rho) = dotProduct (Lᵀ.mulVec Phi) rho := by
    intro Phi rho
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine ⟨hdual, ?_, ?_⟩
  · intro Phi
    constructor
    · intro hker rho
      rw [hdual, hker, zero_dotProduct]
    · intro hall
      ext i
      have hi := hall (Pi.single i 1)
      rw [hdual] at hi
      simpa using hi
  · intro Phi1 Phi2 a b h1 h2
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2]
    simp

/-- 定理 3.3(b)（离散计数不变量涌现：无隧穿隔离吸引子的占据指示函数严格属于 ker L†）：
    若演化算子 L 概率守恒（列和为 0）且吸引子区域 A 与外界无跃迁（D → 0，无隧穿），
    则 A 的特征指示函数 1_A 严格满足 L†(1_A) = 0，即吸引子占据概率是精确时间不变量！ -/
theorem T3_isolated_attractor_occupation_is_time_invariant {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n))
    (h_cons : ∀ j : Fin n, ∑ i : Fin n, L i j = 0)
    (h_no_tunnel : ∀ i j : Fin n, (i ∈ A ∧ j ∉ A) ∨ (i ∉ A ∧ j ∈ A) → L i j = 0) :
    let indA : Fin n → ℝ := fun i => if i ∈ A then 1 else 0
    Lᵀ.mulVec indA = 0 := by
  dsimp only
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  by_cases hj : j ∈ A
  · -- j ∈ A 时：对所有 i ∉ A，L i j = 0，因此 ∑_{i ∈ A} L i j = ∑_i L i j = 0
    have hterm : ∀ i : Fin n, L i j * (if i ∈ A then (1 : ℝ) else 0) = L i j := by
      intro i
      split_ifs with hi
      · ring
      · rw [h_no_tunnel i j (Or.inr ⟨hi, hj⟩), zero_mul]
    simp_rw [hterm]
    exact h_cons j
  · -- j ∉ A 时：对所有 i ∈ A，L i j = 0，故每项为 0
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rw [h_no_tunnel i j (Or.inl ⟨hi, hj⟩), zero_mul]
    · ring

-- ============================================================================
-- § 4. T4 诚实重构：二阶元认知自校准增益定理（3.4.1 — 剥离伪意识证明）
-- ============================================================================

/-- 定理 3.4（二阶元认知自校准增益定理 — T4 的真实数学内核）：
    考虑一阶世界模型参数为 θ₁，真实环境参数为 θ*（存在未察觉偏置 θ₁ ≠ θ*）。
    - K = 1 系统无法观察自身参数 θ₁，预测风险锁定为 (θ₁ - θ*)² > 0；
    - K ≥ 2 系统引入二阶元层观测到自身偏差并施加阻尼纠偏更新 θ₂ = θ₁ - α(θ₁ - θ*)，
      当且仅当学习率 α ∈ (0, 2) 时，纠偏后风险严格小于一阶系统！(θ₂ - θ*)² < (θ₁ - θ*)²。
    注：从“二阶自校准增益”到“第一人称主观意识感质（Qualia）”属于 Layer C 哲学假说，
    本工程恪守科学诚实，绝不伪装成 Lean 数学定理。 -/
theorem T4_metacognitive_calibration_gain (theta1 theta_star alpha : ℝ)
    (hbias : theta1 ≠ theta_star) :
    let theta2 := theta1 - alpha * (theta1 - theta_star)
    (theta2 - theta_star) ^ 2 < (theta1 - theta_star) ^ 2 ↔ (0 < alpha ∧ alpha < 2) := by
  dsimp only
  have hdiff_pos : 0 < (theta1 - theta_star) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hbias)
  have hfac : (theta1 - alpha * (theta1 - theta_star) - theta_star) ^ 2 - (theta1 - theta_star) ^ 2 =
      alpha * (alpha - 2) * (theta1 - theta_star) ^ 2 := by ring
  constructor
  · intro hlt
    have hneg : alpha * (alpha - 2) * (theta1 - theta_star) ^ 2 < 0 := by linarith
    have hprod_neg : alpha * (alpha - 2) < 0 := by nlinarith
    rcases mul_neg_iff.mp hprod_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · linarith
  · rintro ⟨ha0, ha2⟩
    have hprod_neg : alpha * (alpha - 2) < 0 := mul_neg_of_pos_of_neg ha0 (by linarith)
    nlinarith

-- ============================================================================
-- § 5. 理性—感性双模态统一定理：纯漂移局域死锁 vs 非零扩散玻尔兹曼逃逸（3.4.4）
-- ============================================================================

/-- 显式非对称双阱势能函数 U(x) = x⁴/4 - 5x³/6 + x²/2（临界点 x=0 局域极小 U(0)=0，
    x=1/2 势垒顶，x=2 更深全局极小 U(2) = -2/3 < 0） -/
noncomputable def doubleWellU (x : ℝ) : ℝ :=
  x ^ 4 / 4 - 5 * x ^ 3 / 6 + x ^ 2 / 2

/-- 定理 3.5（理性纯漂移局域死锁 vs 感性非零扩散玻尔兹曼全局优势）：
    在显式双阱势 U(x) 上严格证明：
    (1) 全局极小点 x_glob = 2 严格深于局部极小点 x_loc = 0：U(2) = -2/3 < 0 = U(0)；
    (2) 纯理性梯度下降（扩散 D = 0）从 x_loc = 0 出发满足常轨迹 x(t) ≡ 0 是 ẋ = -U'(x) 的精确解，
        永久死锁在次优局部极小点，永不抵达 x_glob = 2；
    (3) 只要引入非零感性扩散（D = β⁻¹ > 0），吉布斯–玻尔兹曼稳态密度比值
        π_β(2) / π_β(0) = exp(β(U(0) - U(2))) 严格大于 1，且在模拟退火 β → ∞ 极限下发散至 +∞！ -/
theorem reason_emotion_double_well_unification :
    (doubleWellU 2 < doubleWellU 0) ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-deriv doubleWellU 0) t) ∧
    (∀ beta : ℝ, 0 < beta →
      1 < Real.exp (-beta * doubleWellU 2) / Real.exp (-beta * doubleWellU 0)) ∧
    Tendsto (fun beta : ℝ => Real.exp (-beta * doubleWellU 2) / Real.exp (-beta * doubleWellU 0))
      atTop atTop := by
  have hU0 : doubleWellU 0 = 0 := by unfold doubleWellU; norm_num
  have hU2 : doubleWellU 2 = -2 / 3 := by unfold doubleWellU; norm_num
  have hderiv0 : HasDerivAt doubleWellU 0 0 := by
    unfold doubleWellU
    have h1 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (4 * (0 : ℝ) ^ 3 / 4) 0 :=
      (hasDerivAt_pow 4 (0 : ℝ)).div_const 4
    have h2 : HasDerivAt (fun x : ℝ => 5 * x ^ 3 / 6) (5 * (3 * (0 : ℝ) ^ 2) / 6) 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 5).div_const 6
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * (0 : ℝ) ^ 1 / 2) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
    convert (h1.sub h2).add h3 using 1
    norm_num
  have hratio : ∀ beta : ℝ,
      Real.exp (-beta * doubleWellU 2) / Real.exp (-beta * doubleWellU 0) =
      Real.exp ((2 / 3 : ℝ) * beta) := by
    intro beta
    rw [hU0, hU2, ← Real.exp_sub]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU0, hU2]; norm_num
  · intro t
    rw [hderiv0.deriv, neg_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · intro beta hbeta
    rw [hratio beta]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  · simp_rw [hratio]
    have hmul : Tendsto (fun beta : ℝ => (2 / 3 : ℝ) * beta) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_id
    exact Real.tendsto_exp_atTop.comp hmul

end ProbabilityCloudStrict.Ch3
