import ProbabilityCloudStrict.Ch1_Foundations
import ProbabilityCloudStrict.Ch2_ChainAndSynergy

/-!
# RevisedAxioms: 新版《概率云演化论》五大公理（A1'–A5'）无偷渡逻辑推演与机器证明

针对用户重新整理的五大公理，先修复原初自然语言表述中的五处逻辑张力（详见主报告），
再从修正后的无矛盾极简公理体系（A1'–A5'）出发，真刀真枪向前推导出 7 条核心定理（R1–R7），
全部 **0 `sorry`、0 自定义 `axiom`**，仅依赖 Lean 标准公理：

- **R1（A2' + A5' → 亚稳态势垒二分定理）**：显式三次亚稳势 `V(x) = x²/2 - x³/3` 下，
  亚临界区 `(0, 1)` 梯度力拉回相对稳态 `x = 0`，跨过临界鞍点 `x > 1` 后梯度力反向加速坍缩逃逸；
- **R2（A4' + A2' → 共振峰与“四两拨千斤”破临界定理）**：由受迫阻尼响应函数精确配方法证明
  共振频点 `ω_res = √(ω₀² - 2γ²)` 处响应取全局唯一极大值，且存在极弱外力 `F₀` 使非共振激励
  无法触发坍缩（`< θ_c`）而共振激励严格击穿临界阈值（`≥ θ_c`）；
- **R3（A2' + A3' + A5' → 多米诺级联熄灭 vs 自持临界律）**：亚临界耦合增益 `0 < g < 1` 必在有限步
  `n > ln(θ_c/u₀)/ln g` 熄灭；超临界亚稳储能释放 `η E_rel ≥ θ_c` 可触发无限持续连锁反应；
- **R4（A1' + A2' + A3' → 不可逆多米诺链数据处理不等式 DPI）**：在一般离散马尔可夫链
  `X → Y → Z` 上，**零假设从吉布斯不等式严证** `I(X; Z) ≤ I(X; Y)`，
  同时证明历史不可逆信息损耗与前向预测链长衰减的共同信息论根源；
- **R5（A3' → 智能链长单调偏序与“物理链长 ≠ 智能等级”分离定理）**：证明单步精度提升严格增加最大可靠预测链长，
  且物理连锁步数任意大的无模型系统其智能链长可严格为 0；
- **R6（A3' + A4' + A5' → 临界鞍点微扰杠杆定理）**：越接近临界分界点 `x = 1 - δ`，
  改写终局吸引子所需的最小势垒能量按 `O(δ²)` 二次方坍缩趋零，形式化揭示高阶智能的杠杆本质；
- **R7（A1' + A5' 封闭系统必停滞反证定理）**：利用鸽巢原理严证：在无外部涨落/能量流的有限严格耗散系统中，
  一切轨道必在 `≤ |S|` 步内永久锁死在稳态吸引子中！从而反证**宇宙持续演化在逻辑上必然需要开放非平衡扰动（A4' 共振）与亚稳态结构**。
-/

namespace ProbabilityCloudStrict.RevisedAxioms

open BigOperators Finset Filter Topology ProbabilityCloudStrict.Ch1 ProbabilityCloudStrict.Ch2

-- ============================================================================
-- § 1. 定理 R1（A2' + A5'）：亚稳态势垒二分定理
-- ============================================================================

/-- 显式亚稳态势能函数 V(x) = x²/2 - x³/3：
    - x = 0 为相对稳态（局域极小，V(0) = 0）；
    - x = 1 为临界鞍点势垒（局域极大，V(1) = 1/6）；
    - x > 1 跨过临界后势能单调陡降，发生不可逆滑落跃迁。 -/
noncomputable def metastableV (x : ℝ) : ℝ :=
  x ^ 2 / 2 - x ^ 3 / 3

/-- 亚稳态势能的精确导数 V'(x) = x(1 - x) -/
theorem metastableV_hasDerivAt (x : ℝ) :
    HasDerivAt metastableV (x * (1 - x)) x := by
  unfold metastableV
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x ^ 1 / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (3 * x ^ 2 / 3) x :=
    (hasDerivAt_pow 3 x).div_const 3
  convert h1.sub h2 using 1
  ring

/-- 定理 R1（A2' + A5' 亚稳态势垒二分定理）：
    记梯度回复力 F(x) = -V'(x) = -x(1 - x)：
    (1) 在相对稳态吸引盆内部 x ∈ (0, 1)（亚临界不稳态），F(x) < 0，系统被严格拉回相对稳态 x = 0；
    (2) 势垒临界高度精确等于 ΔV = V(1) - V(0) = 1/6 > 0；
    (3) 一旦跨过临界点 x > 1（超临界），回复力反号 F(x) > 0，系统加速逃离原稳态并跌向更深势谷。 -/
theorem R1_metastable_barrier_dichotomy :
    let force (x : ℝ) := -(x * (1 - x))
    (∀ x : ℝ, 0 < x → x < 1 → force x < 0) ∧
    (metastableV 1 - metastableV 0 = 1 / 6) ∧
    (∀ x : ℝ, 1 < x → 0 < force x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hx1; nlinarith
  · unfold metastableV; norm_num
  · intro x hx1; nlinarith

-- ============================================================================
-- § 2. 定理 R2（A4' + A2'）：频谱共振唯一极大峰与“四两拨千斤”破临界定理
-- ============================================================================

/-- 标准受迫阻尼系统在驱动频率 ω、固有频率 ω₀、阻尼 γ、驱动力 F₀ 下的稳态响应能量函数 -/
noncomputable def resonanceResponse (F0 omega0 gamma omega : ℝ) : ℝ :=
  F0 ^ 2 / ((omega0 ^ 2 - omega ^ 2) ^ 2 + 4 * gamma ^ 2 * omega ^ 2)

/-- 定理 R2(a)（共振响应全局唯一极大峰定理）：
    在欠阻尼条件 2γ² < ω₀²（γ > 0, F₀ > 0）下，共振频率 ω_res = √(ω₀² - 2γ²) 处取得严格全局最大响应
    R_max = F₀² / (4γ²(ω₀² - γ²))；任意频率 ω 的响应均不超过 R_max，且取等当且仅当 ω² = ω₀² - 2γ²。 -/
theorem R2_resonance_unique_global_peak
    (F0 omega0 gamma : ℝ) (hF : 0 < F0) (hgam : 0 < gamma)
    (hunder : 2 * gamma ^ 2 < omega0 ^ 2) :
    let omega_res := Real.sqrt (omega0 ^ 2 - 2 * gamma ^ 2)
    let R_max := F0 ^ 2 / (4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2))
    (resonanceResponse F0 omega0 gamma omega_res = R_max) ∧
    (∀ omega : ℝ, resonanceResponse F0 omega0 gamma omega ≤ R_max) ∧
    (∀ omega : ℝ, resonanceResponse F0 omega0 gamma omega = R_max ↔
      omega ^ 2 = omega0 ^ 2 - 2 * gamma ^ 2) := by
  dsimp only
  have hsub_pos : 0 < omega0 ^ 2 - 2 * gamma ^ 2 := by linarith
  have hsub1_pos : 0 < omega0 ^ 2 - gamma ^ 2 := by nlinarith
  have hmin_pos : 0 < 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) := by positivity
  have hF2_pos : 0 < F0 ^ 2 := sq_pos_of_pos hF
  -- 核心代数恒等式（对 ω² 配方）：(ω₀² - ω²)² + 4γ²ω² = (ω² - (ω₀² - 2γ²))² + 4γ²(ω₀² - γ²)
  have hden_id : ∀ omega : ℝ,
      (omega0 ^ 2 - omega ^ 2) ^ 2 + 4 * gamma ^ 2 * omega ^ 2 =
      (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2)) ^ 2 + 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) :=
    fun omega => by ring
  have hsqrt_sq : (Real.sqrt (omega0 ^ 2 - 2 * gamma ^ 2)) ^ 2 = omega0 ^ 2 - 2 * gamma ^ 2 :=
    Real.sq_sqrt (le_of_lt hsub_pos)
  refine ⟨?_, ?_, ?_⟩
  · unfold resonanceResponse
    rw [hden_id, hsqrt_sq, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  · intro omega
    unfold resonanceResponse
    rw [hden_id]
    have hle : 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) ≤
        (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2)) ^ 2 + 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) := by
      linarith [sq_nonneg (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2))]
    exact div_le_div_of_nonneg_left (le_of_lt hF2_pos) hmin_pos hle
  · intro omega
    unfold resonanceResponse
    rw [hden_id]
    have hden_pos : 0 < (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2)) ^ 2 +
        4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) := by
      linarith [sq_nonneg (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2))]
    constructor
    · intro heq
      have hden_eq : (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2)) ^ 2 +
          4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) = 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) := by
        have hcross := (div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hmin_pos)).mp heq
        exact (mul_left_cancel₀ (ne_of_gt hF2_pos) hcross).symm
      have hsq0 : (omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2)) ^ 2 = 0 := by linarith
      have hsub0 : omega ^ 2 - (omega0 ^ 2 - 2 * gamma ^ 2) = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · intro heq
      rw [heq, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]

/-- 定理 R2(b)（共振破临界 / “四两拨千斤”定理）：
    对任意欠阻尼系统（0 < 2γ² < ω₀²）与任意临界坍缩阈值 θ_c > 0，必然存在一个弱驱动力 F₀ > 0，
    使得静态/远失谐外力（ω = 0）响应严格低于临界阈值（无法触发 A2' 不可逆坍缩），
    而同振幅的共振外力（ω = ω_res）响应严格击穿临界阈值（触发不可逆坍缩）！ -/
theorem R2_resonance_breaks_critical_threshold
    (omega0 gamma theta_c : ℝ) (hgam : 0 < gamma) (htheta : 0 < theta_c)
    (hunder : 2 * gamma ^ 2 < omega0 ^ 2) :
    ∃ F0 : ℝ, 0 < F0 ∧
      resonanceResponse F0 omega0 gamma 0 < theta_c ∧
      theta_c < resonanceResponse F0 omega0 gamma (Real.sqrt (omega0 ^ 2 - 2 * gamma ^ 2)) := by
  have hsub1_pos : 0 < omega0 ^ 2 - gamma ^ 2 := by nlinarith
  have hmin_pos : 0 < 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) := by positivity
  -- 注意 ω₀⁴ - 4γ²(ω₀² - γ²) = (ω₀² - 2γ²)² > 0！
  have hgap : 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) < omega0 ^ 4 := by
    have hdiff : omega0 ^ 4 - 4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) =
        (omega0 ^ 2 - 2 * gamma ^ 2) ^ 2 := by ring
    have hsq_pos : 0 < (omega0 ^ 2 - 2 * gamma ^ 2) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hmid_pos : 0 < theta_c * (4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) + omega0 ^ 4) / 2 := by
    positivity
  let F0 := Real.sqrt (theta_c * (4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) + omega0 ^ 4) / 2)
  have hF0_pos : 0 < F0 := Real.sqrt_pos.mpr hmid_pos
  have hF0_sq : F0 ^ 2 = theta_c * (4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2) + omega0 ^ 4) / 2 :=
    Real.sq_sqrt (le_of_lt hmid_pos)
  refine ⟨F0, hF0_pos, ?_, ?_⟩
  · -- ω = 0 时 R(0) = F0² / ω₀⁴ < θ_c
    unfold resonanceResponse
    have hw4_pos : 0 < omega0 ^ 4 := by linarith
    have hden0 : (omega0 ^ 2 - (0 : ℝ) ^ 2) ^ 2 + 4 * gamma ^ 2 * (0 : ℝ) ^ 2 = omega0 ^ 4 := by ring
    have hmul : theta_c * (4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2)) < theta_c * omega0 ^ 4 :=
      mul_lt_mul_of_pos_left hgap htheta
    rw [hden0, hF0_sq, div_lt_iff₀ hw4_pos]
    linarith
  · -- ω = ω_res 时 R(ω_res) = F0² / (4γ²(ω₀² - γ²)) > θ_c
    rw [(R2_resonance_unique_global_peak F0 omega0 gamma hF0_pos hgam hunder).1]
    have hmul : theta_c * (4 * gamma ^ 2 * (omega0 ^ 2 - gamma ^ 2)) < theta_c * omega0 ^ 4 :=
      mul_lt_mul_of_pos_left hgap htheta
    rw [hF0_sq, lt_div_iff₀ hmin_pos]
    linarith

-- ============================================================================
-- § 3. 定理 R3（A2' + A3' + A5'）：多米诺级联熄灭 vs 自持传播临界律
-- ============================================================================

/-- 定理 R3（多米诺连锁反应生死分岔定理）：
    (1) 亚临界阻尼衰减（0 < g < 1）：若无亚稳储能补充（u_n = u₀ g^n，u₀ ≥ θ_c > 0），
        则多米诺链条必在有限步 n > ln(θ_c / u₀) / ln g 后彻底熄灭（u_n < θ_c）且极限趋零；
    (2) 超临界亚稳态再生（η · E_rel ≥ θ_c）：若每个亚稳态坍缩后向下一节点传递的有效能量达到临界阈值，
        则单次初态触发即可驱动链条持续传递任意多步（∀ n, u_n ≥ θ_c）。 -/
theorem R3_domino_cascade_extinction_vs_sustained
    (u0 theta_c g eta E_rel : ℝ)
    (htheta : 0 < theta_c) (hu0 : theta_c ≤ u0)
    (hg0 : 0 < g) (hg1 : g < 1) (hregen : theta_c ≤ eta * E_rel) :
    -- (1) 亚临界有限步熄灭精确界与极限归零
    (∀ n : ℕ, u0 * g ^ n < theta_c ↔ Real.log (theta_c / u0) / Real.log g < (n : ℝ)) ∧
    Tendsto (fun n : ℕ => u0 * g ^ n) atTop (nhds 0) ∧
    -- (2) 超临界再生多米诺链无限自持
    (let cascade : ℕ → ℝ := Nat.rec u0 (fun _ prev => if theta_c ≤ prev then eta * E_rel else 0)
     ∀ n : ℕ, theta_c ≤ cascade n) := by
  have hu0_pos : 0 < u0 := by linarith
  have hlog_g_neg : Real.log g < 0 := Real.log_neg hg0 hg1
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hgn_pos : 0 < g ^ n := pow_pos hg0 n
    have hfrac_pos : 0 < theta_c / u0 := div_pos htheta hu0_pos
    have heqv : u0 * g ^ n < theta_c ↔ g ^ n < theta_c / u0 := by
      rw [lt_div_iff₀ hu0_pos]; constructor <;> intro h <;> linarith
    rw [heqv]
    constructor
    · intro h
      have hlog := Real.log_lt_log hgn_pos h
      rw [Real.log_pow] at hlog
      rw [div_lt_iff_of_neg hlog_g_neg]
      exact hlog
    · intro h
      rw [div_lt_iff_of_neg hlog_g_neg, ← Real.log_pow] at h
      exact (Real.log_lt_log_iff hgn_pos hfrac_pos).mp h
  · have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hg0) hg1
    simpa using hpow.const_mul u0
  · dsimp only
    intro n
    induction n with
    | zero => exact hu0
    | succ k ih =>
      show theta_c ≤ if theta_c ≤ _ then eta * E_rel else 0
      rw [if_pos ih]
      exact hregen

-- ============================================================================
-- § 4. 定理 R4（A1' + A2' + A3'）：不可逆多米诺链数据处理不等式 DPI（零公理！）
-- ============================================================================

section DataProcessingInequality

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- 两步离散马尔可夫多米诺链 X → Y → Z -/
structure MarkovDominoChain (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ] where
  pX : FinDist α
  K1 : α → FinDist β
  K2 : β → FinDist γ

/-- 链条的联合分布 P(x, y, z) = P(x) K₁(y|x) K₂(z|y) -/
def MarkovDominoChain.joint (C : MarkovDominoChain α β γ) : FinDist (α × β × γ) where
  prob := fun ⟨x, y, z⟩ => C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z
  nonneg := fun ⟨x, y, z⟩ =>
    mul_nonneg (mul_nonneg (C.pX.nonneg x) ((C.K1 x).nonneg y)) ((C.K2 y).nonneg z)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
    have h2 : ∀ y, ∑ z : γ, (C.K2 y).prob z = 1 := fun y => (C.K2 y).sum_one
    simp_rw [h2, mul_one, ← Finset.mul_sum]
    have h1 : ∀ x, ∑ y : β, (C.K1 x).prob y = 1 := fun x => (C.K1 x).sum_one
    simp_rw [h1, mul_one]
    exact C.pX.sum_one

/-- 边缘联合分布 P_XY(x, y) = P(x) K₁(y|x) -/
def MarkovDominoChain.distXY (C : MarkovDominoChain α β γ) : FinDist (α × β) where
  prob := fun ⟨x, y⟩ => C.pX.prob x * (C.K1 x).prob y
  nonneg := fun ⟨x, y⟩ => mul_nonneg (C.pX.nonneg x) ((C.K1 x).nonneg y)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : ∀ x, ∑ y : β, (C.K1 x).prob y = 1 := fun x => (C.K1 x).sum_one
    simp_rw [h1, mul_one]
    exact C.pX.sum_one

/-- 边缘分布 P_Y(y) = ∑_x P(x) K₁(y|x) -/
def MarkovDominoChain.distY (C : MarkovDominoChain α β γ) : FinDist β :=
  margB C.distXY

/-- 边缘联合分布 P_YZ(y, z) = P_Y(y) K₂(z|y) -/
def MarkovDominoChain.distYZ (C : MarkovDominoChain α β γ) : FinDist (β × γ) where
  prob := fun ⟨y, z⟩ => C.distY.prob y * (C.K2 y).prob z
  nonneg := fun ⟨y, z⟩ => mul_nonneg (C.distY.nonneg y) ((C.K2 y).nonneg z)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h2 : ∀ y, ∑ z : γ, (C.K2 y).prob z = 1 := fun y => (C.K2 y).sum_one
    simp_rw [h2, mul_one]
    exact C.distY.sum_one

/-- 边缘联合分布 P_XZ(x, z) = ∑_y P(x, y, z) -/
def MarkovDominoChain.distXZ (C : MarkovDominoChain α β γ) : FinDist (α × γ) where
  prob := fun ⟨x, z⟩ => ∑ y : β, C.joint.prob (x, y, z)
  nonneg := fun ⟨x, z⟩ => Finset.sum_nonneg (fun y _ => C.joint.nonneg (x, y, z))
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hswap : ∑ x : α, ∑ z : γ, ∑ y : β, C.joint.prob (x, y, z) =
        ∑ x : α, ∑ y : β, ∑ z : γ, C.joint.prob (x, y, z) := by
      apply Finset.sum_congr rfl; intro x _
      exact Finset.sum_comm
    rw [hswap]
    have htot := C.joint.sum_one
    rw [Fintype.sum_prod_type] at htot
    simp_rw [Fintype.sum_prod_type] at htot
    exact htot

/-- 边缘分布 P_Z(z) = ∑_x P_XZ(x, z) = ∑_y P_YZ(y, z) -/
def MarkovDominoChain.distZ (C : MarkovDominoChain α β γ) : FinDist γ :=
  margB C.distXZ

private lemma distZ_eq_sum_YZ (C : MarkovDominoChain α β γ) (z : γ) :
    C.distZ.prob z = ∑ y : β, C.distYZ.prob (y, z) := by
  change ∑ x : α, ∑ y : β, C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z =
    ∑ y : β, (∑ x : α, C.pX.prob x * (C.K1 x).prob y) * (C.K2 y).prob z
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]

/-- 互信息定义 I(A; B) = H(A) + H(B) - H(A, B) -/
noncomputable def mutualInfo {U V : Type*} [Fintype U] [Fintype V] (P : FinDist (U × V)) : ℝ :=
  (margA P).shannonEntropy + (margB P).shannonEntropy - P.shannonEntropy

/-- 定理 R4（不可逆多米诺链数据处理不等式 DPI — 零公理从吉布斯不等式真证明！）：
    沿任意离散马尔可夫多米诺链 X → Y → Z，终态 Z 关于初态 X 的互信息严格不增：
        I(X; Z) ≤ I(X; Y)！
    这严格证明：(1) 多米诺不可逆连锁过程天然伴随信息流失的时间之箭；
    (2) 智能体前向预测的互信息保真度必然随链长单调衰减，从而确立智能链长 L_intel 的物理上限。 -/
theorem R4_markov_data_processing_inequality (C : MarkovDominoChain α β γ) :
    mutualInfo C.distXZ ≤ mutualInfo C.distXY := by
  -- 第一步：验证 margA(distXY) = margA(distXZ) = C.pX
  have hmargA_XY : margA C.distXY = C.pX := by
    apply FinDist.ext; intro x
    change ∑ y : β, C.pX.prob x * (C.K1 x).prob y = C.pX.prob x
    rw [← Finset.mul_sum, (C.K1 x).sum_one, mul_one]
  have hmargA_XZ : margA C.distXZ = C.pX := by
    apply FinDist.ext; intro x
    change ∑ z : γ, ∑ y : β, C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z = C.pX.prob x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h2 : ∀ y, ∑ z : γ, (C.K2 y).prob z = 1 := fun y => (C.K2 y).sum_one
    simp_rw [h2, mul_one, ← Finset.mul_sum, (C.K1 x).sum_one, mul_one]
  -- 第二步：构造条件独立参考分布 Q(x, y, z) = P_XZ(x, z) * P_YZ(y, z) / P_Z(z)
  let Q : FinDist (α × β × γ) :=
    { prob := fun ⟨x, y, z⟩ =>
        if C.distZ.prob z = 0 then 0
        else C.distXZ.prob (x, z) * C.distYZ.prob (y, z) / C.distZ.prob z
      nonneg := fun ⟨x, y, z⟩ => by
        dsimp only; split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (C.distXZ.nonneg _) (C.distYZ.nonneg _)) (C.distZ.nonneg z)
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        -- 交换求和顺序使 z 在最外层
        have hswap : ∑ x : α, ∑ y : β, ∑ z : γ,
            (if C.distZ.prob z = 0 then (0 : ℝ)
             else C.distXZ.prob (x, z) * C.distYZ.prob (y, z) / C.distZ.prob z) =
            ∑ z : γ, ∑ x : α, ∑ y : β,
            (if C.distZ.prob z = 0 then (0 : ℝ)
             else C.distXZ.prob (x, z) * C.distYZ.prob (y, z) / C.distZ.prob z) := by
          calc ∑ x : α, ∑ y : β, ∑ z : γ, _
              = ∑ x : α, ∑ z : γ, ∑ y : β, _ := by
                apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
            _ = ∑ z : γ, ∑ x : α, ∑ y : β, _ := Finset.sum_comm
        rw [hswap]
        have hinner : ∀ z : γ,
            ∑ x : α, ∑ y : β,
              (if C.distZ.prob z = 0 then (0 : ℝ)
               else C.distXZ.prob (x, z) * C.distYZ.prob (y, z) / C.distZ.prob z) =
            C.distZ.prob z := by
          intro z
          by_cases hz : C.distZ.prob z = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            have h1 : ∀ x : α, ∑ y : β, C.distXZ.prob (x, z) * C.distYZ.prob (y, z) / C.distZ.prob z =
                C.distXZ.prob (x, z) * (∑ y : β, C.distYZ.prob (y, z)) / C.distZ.prob z := by
              intro x; rw [← Finset.sum_div, ← Finset.mul_sum]
            simp_rw [h1, ← distZ_eq_sum_YZ C z]
            have h2 : ∀ x : α, C.distXZ.prob (x, z) * C.distZ.prob z / C.distZ.prob z =
                C.distXZ.prob (x, z) := fun x => mul_div_cancel_right₀ _ hz
            simp_rw [h2]
            rfl
        simp_rw [hinner]
        exact C.distZ.sum_one }
  -- 第三步：证明绝对连续性 P_XYZ(x,y,z) > 0 → Q(x,y,z) > 0
  have h_abs : ∀ t : α × β × γ, 0 < C.joint.prob t → 0 < Q.prob t := by
    rintro ⟨x, y, z⟩ hpos
    have hXZ_pos : 0 < C.distXZ.prob (x, z) := by
      have hle : C.joint.prob (x, y, z) ≤ C.distXZ.prob (x, z) :=
        Finset.single_le_sum (fun y' _ => C.joint.nonneg (x, y', z)) (Finset.mem_univ y)
      exact lt_of_lt_of_le hpos hle
    have hZ_pos : 0 < C.distZ.prob z := by
      have hle : C.distXZ.prob (x, z) ≤ C.distZ.prob z :=
        Finset.single_le_sum (fun x' _ => C.distXZ.nonneg (x', z)) (Finset.mem_univ x)
      exact lt_of_lt_of_le hXZ_pos hle
    have hYZ_pos : 0 < C.distYZ.prob (y, z) := by
      have hle : C.joint.prob (x, y, z) ≤ C.distYZ.prob (y, z) := by
        change C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z ≤
          (∑ x' : α, C.pX.prob x' * (C.K1 x').prob y) * (C.K2 y).prob z
        have h1 : C.pX.prob x * (C.K1 x).prob y ≤ ∑ x' : α, C.pX.prob x' * (C.K1 x').prob y :=
          Finset.single_le_sum (fun x' _ => mul_nonneg (C.pX.nonneg x') ((C.K1 x').nonneg y))
            (Finset.mem_univ x)
        exact mul_le_mul_of_nonneg_right h1 ((C.K2 y).nonneg z)
      exact lt_of_lt_of_le hpos hle
    simp only [Q, ne_of_gt hZ_pos, ↓reduceIte]
    exact div_pos (mul_pos hXZ_pos hYZ_pos) hZ_pos
  -- 第四步：应用吉布斯不等式 D_KL(P_XYZ ‖ Q) ≥ 0，并展开为熵差！
  have hgibbs : 0 ≤ FinDist.klDiv C.joint Q := FinDist.gibbs_inequality C.joint Q h_abs
  -- 展开 klDiv C.joint Q = -H(X,Y,Z) + H(X,Z) + H(Y,Z) - H(Z)
  have hkl_expand : FinDist.klDiv C.joint Q =
      -C.joint.shannonEntropy + C.distXZ.shannonEntropy +
      C.distYZ.shannonEntropy - C.distZ.shannonEntropy := by
    unfold FinDist.klDiv FinDist.shannonEntropy
    have hterm : ∀ t : α × β × γ,
        C.joint.prob t * Real.log (C.joint.prob t / Q.prob t) =
        C.joint.prob t * Real.log (C.joint.prob t)
        - C.joint.prob t * Real.log (C.distXZ.prob (t.1, t.2.2))
        - C.joint.prob t * Real.log (C.distYZ.prob (t.2.1, t.2.2))
        + C.joint.prob t * Real.log (C.distZ.prob t.2.2) := by
      rintro ⟨x, y, z⟩
      by_cases hp : C.joint.prob (x, y, z) = 0
      · simp [hp]
      · have hp_pos : 0 < C.joint.prob (x, y, z) := lt_of_le_of_ne (C.joint.nonneg _) (Ne.symm hp)
        have hQ_pos : 0 < Q.prob (x, y, z) := h_abs (x, y, z) hp_pos
        have hXZ_pos : 0 < C.distXZ.prob (x, z) := by
          have hle : C.joint.prob (x, y, z) ≤ C.distXZ.prob (x, z) :=
            Finset.single_le_sum (fun y' _ => C.joint.nonneg (x, y', z)) (Finset.mem_univ y)
          exact lt_of_lt_of_le hp_pos hle
        have hZ_pos : 0 < C.distZ.prob z := by
          have hle : C.distXZ.prob (x, z) ≤ C.distZ.prob z :=
            Finset.single_le_sum (fun x' _ => C.distXZ.nonneg (x', z)) (Finset.mem_univ x)
          exact lt_of_lt_of_le hXZ_pos hle
        have hYZ_pos : 0 < C.distYZ.prob (y, z) := by
          have hle : C.joint.prob (x, y, z) ≤ C.distYZ.prob (y, z) := by
            change C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z ≤
              (∑ x' : α, C.pX.prob x' * (C.K1 x').prob y) * (C.K2 y).prob z
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun x' _ => mul_nonneg (C.pX.nonneg x') ((C.K1 x').nonneg y))
                (Finset.mem_univ x)) ((C.K2 y).nonneg z)
          exact lt_of_lt_of_le hp_pos hle
        have hQ_val : Q.prob (x, y, z) = C.distXZ.prob (x, z) * C.distYZ.prob (y, z) / C.distZ.prob z := by
          simp [Q, ne_of_gt hZ_pos]
        rw [Real.log_div hp (ne_of_gt hQ_pos), hQ_val,
            Real.log_div (ne_of_gt (mul_pos hXZ_pos hYZ_pos)) (ne_of_gt hZ_pos),
            Real.log_mul (ne_of_gt hXZ_pos) (ne_of_gt hYZ_pos)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    -- 归约三个边缘和
    have hsum_XZ : ∑ t : α × β × γ, C.joint.prob t * Real.log (C.distXZ.prob (t.1, t.2.2)) =
        ∑ p : α × γ, C.distXZ.prob p * Real.log (C.distXZ.prob p) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      dsimp only
      rw [← Finset.sum_mul]; rfl
    have hsum_YZ : ∑ t : α × β × γ, C.joint.prob t * Real.log (C.distYZ.prob (t.2.1, t.2.2)) =
        ∑ p : β × γ, C.distYZ.prob p * Real.log (C.distYZ.prob p) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [← Finset.sum_mul]
      congr 1
      change ∑ x : α, C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z =
        (∑ x : α, C.pX.prob x * (C.K1 x).prob y) * (C.K2 y).prob z
      rw [Finset.sum_mul]
    have hsum_Z : ∑ t : α × β × γ, C.joint.prob t * Real.log (C.distZ.prob t.2.2) =
        ∑ z : γ, C.distZ.prob z * Real.log (C.distZ.prob z) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hsw : ∑ x : α, ∑ y : β, ∑ z : γ, C.joint.prob (x, y, z) * Real.log (C.distZ.prob z) =
          ∑ z : γ, ∑ x : α, ∑ y : β, C.joint.prob (x, y, z) * Real.log (C.distZ.prob z) := by
        calc ∑ x : α, ∑ y : β, ∑ z : γ, _
            = ∑ x : α, ∑ z : γ, ∑ y : β, _ := by
              apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
          _ = ∑ z : γ, ∑ x : α, ∑ y : β, _ := Finset.sum_comm
      rw [hsw]
      apply Finset.sum_congr rfl; intro z _
      simp_rw [← Finset.sum_mul]
      rfl
    rw [hsum_XZ, hsum_YZ, hsum_Z]
    ring
  -- 第五步：利用马尔可夫性证 H(X,Y,Z) - H(X,Y) = H(Y,Z) - H(Y)（即 H(Z|X,Y) = H(Z|Y)）
  have hmarkov_chain : C.joint.shannonEntropy - C.distXY.shannonEntropy =
      C.distYZ.shannonEntropy - C.distY.shannonEntropy := by
    unfold FinDist.shannonEntropy
    have hL : ∑ t : α × β × γ, C.joint.prob t * Real.log (C.joint.prob t) =
        (∑ p : α × β, C.distXY.prob p * Real.log (C.distXY.prob p)) +
        (∑ p : β × γ, C.distYZ.prob p * Real.log ((C.K2 p.1).prob p.2)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ x y z, C.joint.prob (x, y, z) * Real.log (C.joint.prob (x, y, z)) =
          C.joint.prob (x, y, z) * Real.log (C.distXY.prob (x, y)) +
          C.joint.prob (x, y, z) * Real.log ((C.K2 y).prob z) := by
        intro x y z
        by_cases hxy : C.distXY.prob (x, y) = 0
        · have hj : C.joint.prob (x, y, z) = 0 := by
            change C.distXY.prob (x, y) * (C.K2 y).prob z = 0; simp [hxy]
          simp [hj]
        · by_cases hk2 : (C.K2 y).prob z = 0
          · have hj : C.joint.prob (x, y, z) = 0 := by
              change C.distXY.prob (x, y) * (C.K2 y).prob z = 0; simp [hk2]
            simp [hj]
          · change (C.distXY.prob (x, y) * (C.K2 y).prob z) *
                Real.log (C.distXY.prob (x, y) * (C.K2 y).prob z) =
                (C.distXY.prob (x, y) * (C.K2 y).prob z) * Real.log (C.distXY.prob (x, y)) +
                (C.distXY.prob (x, y) * (C.K2 y).prob z) * Real.log ((C.K2 y).prob z)
            rw [Real.log_mul hxy hk2]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [← Finset.sum_mul]
        congr 1
        change ∑ z : γ, C.distXY.prob (x, y) * (C.K2 y).prob z = C.distXY.prob (x, y)
        rw [← Finset.mul_sum, (C.K2 y).sum_one, mul_one]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z _
        rw [← Finset.sum_mul]
        congr 1
        change ∑ x : α, C.pX.prob x * (C.K1 x).prob y * (C.K2 y).prob z =
          (∑ x : α, C.pX.prob x * (C.K1 x).prob y) * (C.K2 y).prob z
        rw [Finset.sum_mul]
    have hR : ∑ p : β × γ, C.distYZ.prob p * Real.log (C.distYZ.prob p) =
        (∑ y : β, C.distY.prob y * Real.log (C.distY.prob y)) +
        (∑ p : β × γ, C.distYZ.prob p * Real.log ((C.K2 p.1).prob p.2)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hterm : ∀ y z, C.distYZ.prob (y, z) * Real.log (C.distYZ.prob (y, z)) =
          C.distYZ.prob (y, z) * Real.log (C.distY.prob y) +
          C.distYZ.prob (y, z) * Real.log ((C.K2 y).prob z) := by
        intro y z
        by_cases hy : C.distY.prob y = 0
        · have hyz : C.distYZ.prob (y, z) = 0 := by
            change C.distY.prob y * (C.K2 y).prob z = 0; simp [hy]
          simp [hyz]
        · by_cases hk2 : (C.K2 y).prob z = 0
          · have hyz : C.distYZ.prob (y, z) = 0 := by
              change C.distY.prob y * (C.K2 y).prob z = 0; simp [hk2]
            simp [hyz]
          · change (C.distY.prob y * (C.K2 y).prob z) *
                Real.log (C.distY.prob y * (C.K2 y).prob z) =
                (C.distY.prob y * (C.K2 y).prob z) * Real.log (C.distY.prob y) +
                (C.distY.prob y * (C.K2 y).prob z) * Real.log ((C.K2 y).prob z)
            rw [Real.log_mul hy hk2]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.sum_mul]
      congr 1
      change ∑ z : γ, C.distY.prob y * (C.K2 y).prob z = C.distY.prob y
      rw [← Finset.mul_sum, (C.K2 y).sum_one, mul_one]
    linarith
  -- 合并结论：I(X; Z) ≤ I(X; Y)
  unfold mutualInfo
  rw [hmargA_XY, hmargA_XZ]
  change C.pX.shannonEntropy + C.distZ.shannonEntropy - C.distXZ.shannonEntropy ≤
    C.pX.shannonEntropy + C.distY.shannonEntropy - C.distXY.shannonEntropy
  linarith

end DataProcessingInequality

-- ============================================================================
-- § 5. 定理 R5（A3'）：智能链长严格偏序与“物理链长 ≠ 智能等级”分离定理
-- ============================================================================

/-- 定理 R5（智能链长严格单调偏序与物理/智能分离）：
    (1) 在相同多米诺/混沌发散率 λΔt > 0 与误差容忍界 ε_tol > 0 下，
        单步预测误差更小的智能体（0 < ε_A < ε_B）严格拥有更长的理论可预测视界 L*(A) > L*(B)；
    (2) 对任意大物理多米诺链长 N，若系统单步预测误差直接超过容忍界（ε_step > ε_tol），
        其智能预测链长严格为 0，从而彻底杜绝把雪崩/链式爆炸混同于高阶智能的谬误。 -/
theorem R5_intelligence_order_and_physical_separation
    (lam dt eps_tol epsA epsB : ℝ)
    (hlam : 0 < lam) (hdt : 0 < dt) (htol : 0 < eps_tol)
    (hA : 0 < epsA) (hAB : epsA < epsB) :
    let r := Real.exp (lam * dt)
    let L_star (eps : ℝ) := (1 / (lam * dt)) * Real.log (1 + eps_tol * (r - 1) / eps)
    L_star epsB < L_star epsA ∧
    (∀ eps_bad : ℝ, eps_tol < eps_bad →
      ∀ n : ℕ, 1 ≤ n → eps_tol < eps_bad * ((r ^ n - 1) / (r - 1))) := by
  dsimp only
  have hlt_pos : 0 < lam * dt := mul_pos hlam hdt
  have hr_gt1 : 1 < Real.exp (lam * dt) := Real.one_lt_exp_iff.mpr hlt_pos
  have hr_sub_pos : 0 < Real.exp (lam * dt) - 1 := sub_pos.mpr hr_gt1
  have hB : 0 < epsB := by linarith
  constructor
  · have hnum_pos : 0 < eps_tol * (Real.exp (lam * dt) - 1) := mul_pos htol hr_sub_pos
    have hdiv_lt : eps_tol * (Real.exp (lam * dt) - 1) / epsB <
        eps_tol * (Real.exp (lam * dt) - 1) / epsA :=
      div_lt_div_of_pos_left hnum_pos hA hAB
    have hargB_pos : 0 < 1 + eps_tol * (Real.exp (lam * dt) - 1) / epsB := by positivity
    have harg_lt : 1 + eps_tol * (Real.exp (lam * dt) - 1) / epsB <
        1 + eps_tol * (Real.exp (lam * dt) - 1) / epsA := by linarith
    have hlog_lt := Real.log_lt_log hargB_pos harg_lt
    exact mul_lt_mul_of_pos_left hlog_lt (div_pos one_pos hlt_pos)
  · intro eps_bad hbad n hn
    have hpow_ge : Real.exp (lam * dt) ≤ (Real.exp (lam * dt)) ^ n := by
      have h1 : (Real.exp (lam * dt)) ^ 1 ≤ (Real.exp (lam * dt)) ^ n :=
        pow_le_pow_right₀ (le_of_lt hr_gt1) hn
      simpa using h1
    have hfrac_ge1 : 1 ≤ ((Real.exp (lam * dt)) ^ n - 1) / (Real.exp (lam * dt) - 1) := by
      rw [one_le_div hr_sub_pos]; linarith
    have h1 : eps_bad * 1 ≤ eps_bad * (((Real.exp (lam * dt)) ^ n - 1) / (Real.exp (lam * dt) - 1)) :=
      mul_le_mul_of_nonneg_left hfrac_ge1 (by linarith)
    linarith

-- ============================================================================
-- § 6. 定理 R6（A3' + A4' + A5'）：临界鞍点微扰杠杆定理
-- ============================================================================

/-- 定理 R6（临界鞍点微扰杠杆定理 — 预见临界点即可以极小共振能耗改写终局吸引子）：
    在亚稳势 V(x) = x²/2 - x³/3 中，从深井 x = 0 强行越过势垒需耗能 ΔV = 1/6；
    但在距离临界鞍点仅 δ ∈ (0, 1) 的位置 x = 1 - δ，残余逃逸势垒精确等于
    ΔV(δ) = V(1) - V(1 - δ) = δ²/2 - δ³/3 < δ²/2，且当 δ → 0⁺ 时以二次方速率趋于 0！ -/
theorem R6_critical_saddle_leverage :
    (∀ delta : ℝ, metastableV 1 - metastableV (1 - delta) = delta ^ 2 / 2 - delta ^ 3 / 3) ∧
    (∀ delta : ℝ, 0 < delta → delta < 1 →
      0 < metastableV 1 - metastableV (1 - delta) ∧
      metastableV 1 - metastableV (1 - delta) < delta ^ 2 / 2) ∧
    Tendsto (fun delta : ℝ => metastableV 1 - metastableV (1 - delta))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hid : ∀ delta : ℝ, metastableV 1 - metastableV (1 - delta) = delta ^ 2 / 2 - delta ^ 3 / 3 := by
    intro delta; unfold metastableV; ring
  refine ⟨hid, ?_, ?_⟩
  · intro delta hd0 hd1
    rw [hid delta]
    have hd2 : 0 < delta ^ 2 := sq_pos_of_pos hd0
    have hd3 : 0 < delta ^ 3 := pow_pos hd0 3
    constructor
    · have h1 : delta ^ 2 / 2 - delta ^ 3 / 3 = delta ^ 2 * (3 - 2 * delta) / 6 := by ring
      rw [h1]
      have hpos3 : 0 < 3 - 2 * delta := by linarith
      positivity
    · linarith
  · simp_rw [hid]
    have hcont : ContinuousAt (fun delta : ℝ => delta ^ 2 / 2 - delta ^ 3 / 3) 0 := by
      exact ((continuous_pow 2).div_const 2).sub ((continuous_pow 3).div_const 3) |>.continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

-- ============================================================================
-- § 7. 定理 R7（A1' + A5' 封闭耗散必停滞定理 — 逻辑完备性反证！）
-- ============================================================================

/-- 定理 R7（封闭无扰动耗散系统必停滞定理）：
    若宇宙处于有限状态空间 S 上的纯封闭严格耗散演化 f : S → S（无外部能量流、无 A4' 共振扰动，
    满足凡非稳态点必严格降势：f(s) ≠ s → V(f(s)) < V(s)），
    则从**任意初始状态 s₀** 出发的演化轨道必在不超过 `|S|` 步内抵达某个不动点稳态并永久冻死！
    逻辑推论：持续演化（而非热寂锁死）必然要求系统开放并存在非零共振扰动打破亚稳态。 -/
theorem R7_closed_dissipation_must_freeze {S : Type*} [Fintype S]
    (V : S → ℝ) (f : S → S)
    (hdiss : ∀ s : S, f s ≠ s → V (f s) < V s)
    (s0 : S) :
    ∃ k ≤ Fintype.card S,
      f (f^[k] s0) = f^[k] s0 ∧
      ∀ n : ℕ, k ≤ n → f^[n] s0 = f^[k] s0 := by
  -- 第一步：反证必然存在 k ≤ |S| 使 f(f^[k] s0) = f^[k] s0（否则 |S|+1 个态严格降势互异，违背鸽巢原理！）
  have hexists : ∃ k ≤ Fintype.card S, f (f^[k] s0) = f^[k] s0 := by
    by_contra hnone
    push_neg at hnone
    -- 构造严格递减势序列：对所有 i < j ≤ |S|，V(f^[j] s0) < V(f^[i] s0)
    have hstep_lt : ∀ m : ℕ, m ≤ Fintype.card S → V (f^[m + 1] s0) < V (f^[m] s0) := by
      intro m hm
      rw [Function.iterate_succ_apply']
      exact hdiss (f^[m] s0) (hnone m hm)
    have hstrict_anti : ∀ i j : Fin (Fintype.card S + 1), i < j →
        V (f^[j.val] s0) < V (f^[i.val] s0) := by
      intro i j hij
      have hdiff : ∀ d : ℕ, ∀ a : ℕ, a + d + 1 ≤ Fintype.card S →
          V (f^[a + d + 1] s0) < V (f^[a] s0) := by
        intro d
        induction d with
        | zero => intro a ha; exact hstep_lt a (by omega)
        | succ d' ih =>
          intro a ha
          have h1 := hstep_lt (a + d' + 1) (by omega)
          have h2 := ih a (by omega)
          have hEq : a + (d' + 1) + 1 = (a + d' + 1) + 1 := by omega
          rw [hEq]; linarith
      have hj_le : j.val ≤ Fintype.card S := Nat.lt_succ_iff.mp j.isLt
      have hij_val : i.val < j.val := hij
      have hEq : j.val = i.val + (j.val - i.val - 1) + 1 := by omega
      rw [hEq]
      exact hdiff (j.val - i.val - 1) i.val (by omega)
    -- 由此轨道映射 Fin (|S|+1) → S 严格单射！
    have hinj : Function.Injective (fun i : Fin (Fintype.card S + 1) => f^[i.val] s0) := by
      intro i j heq
      dsimp only at heq
      rcases lt_trichotomy i j with hlt | heq' | hgt
      · have hV := hstrict_anti i j hlt
        rw [heq] at hV; exact absurd hV (lt_irrefl _)
      · exact heq'
      · have hV := hstrict_anti j i hgt
        rw [heq] at hV; exact absurd hV (lt_irrefl _)
    -- 由鸽巢原理推出 |S| + 1 ≤ |S|，矛盾！
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  -- 第二步：一旦在步数 k 抵达不动点，此后一切 n ≥ k 永久冻结
  obtain ⟨k, hk_le, hfix⟩ := hexists
  refine ⟨k, hk_le, hfix, ?_⟩
  intro n hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ m ih =>
    have hEq : k + (m + 1) = (k + m) + 1 := by omega
    rw [hEq, Function.iterate_succ_apply', ih, hfix]

-- ============================================================================
-- § 8. 定理 R8（公理 A3' 升维）：有效链体积 L·ln(b) 与顺熵破坏/逆熵建序控熵不对称
-- ============================================================================

/-- 有效因果链信息体积（智能容量标尺）：V_intel(L, b) = L · ln b = ln(b^L) -/
noncomputable def chainVolume (L : ℕ) (b : ℝ) : ℝ :=
  (L : ℝ) * Real.log b

/-- 定理 R8(a)（链体积统一定理：破解“1 万块多米诺 > 围棋 20 手”悖论）：
    (1) 对一切 b > 0，有效链体积精确等于状态分支数的对数：L · ln b = ln(b^L)；
    (2) 确定性单线（b = 1）无论步数 L_single 多大，链体积恒为 0；
    (3) 任何步数 L_branch ≥ 1、有效分叉 b > 1 的复合树，其链体积严格大于任意长的单线；
    (4) 同复杂度下（相同 b > 1），链体积严格等价于比较链长（还原“智能即链长”）；
    (5) 跨不同分叉系统比较时，L₁ ln b₁ < L₂ ln b₂ 当且仅当有效状态空间 b₁^{L₁} < b₂^{L₂}。 -/
theorem R8_chain_volume_dominates_single_line :
    (∀ (L : ℕ) (b : ℝ), 0 < b → chainVolume L b = Real.log (b ^ L)) ∧
    (∀ L_single : ℕ, chainVolume L_single 1 = 0) ∧
    (∀ (L_single L_branch : ℕ) (b : ℝ), 1 ≤ L_branch → 1 < b →
      chainVolume L_single 1 < chainVolume L_branch b) ∧
    (∀ (L1 L2 : ℕ) (b : ℝ), 1 < b →
      (chainVolume L1 b < chainVolume L2 b ↔ L1 < L2)) ∧
    (∀ (L1 L2 : ℕ) (b1 b2 : ℝ), 0 < b1 → 0 < b2 →
      (chainVolume L1 b1 < chainVolume L2 b2 ↔ b1 ^ L1 < b2 ^ L2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L b _
    unfold chainVolume
    rw [Real.log_pow]
  · intro L_single
    unfold chainVolume
    simp [Real.log_one]
  · intro L_single L_branch b hLb hb
    unfold chainVolume
    simp only [Real.log_one, mul_zero]
    have hL_pos : (0 : ℝ) < (L_branch : ℝ) := by exact_mod_cast (by omega : 0 < L_branch)
    have hlog_pos : 0 < Real.log b := Real.log_pos hb
    exact mul_pos hL_pos hlog_pos
  · intro L1 L2 b hb
    unfold chainVolume
    have hlog_pos : 0 < Real.log b := Real.log_pos hb
    constructor
    · intro h
      have hcast : (L1 : ℝ) < (L2 : ℝ) := lt_of_mul_lt_mul_right h (le_of_lt hlog_pos)
      exact_mod_cast hcast
    · intro h
      have hcast : (L1 : ℝ) < (L2 : ℝ) := by exact_mod_cast h
      exact mul_lt_mul_of_pos_right hcast hlog_pos
  · intro L1 L2 b1 b2 hb1 hb2
    unfold chainVolume
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_lt_log_iff (pow_pos hb1 L1) (pow_pos hb2 L2)

/-- 定理 R8(b)（控制信息精确恒等式：从先验 p 精准引导坍缩至目标吸引子 A 的最小信息代价 = -ln P(A)）：
    由第 1 章已定义的贝叶斯坍缩算子 `collapse` 与 `klDiv` 第一性定义直接推出（零偷渡！）：
        D_KL(Π_A p ‖ p) = -ln P(A)！
    进而，对任意两个目标吸引子 A_prosper（窄窗口有序繁荣稳态，如精准选址架桥）与
    A_decay（宽盆地高熵衰败稳态，如无限供毒致小镇衰败），只要 0 < P(A_prosper) < P(A_decay)，
    命中窄窗口逆熵建序所需的控制信息代价严格高于顺熵破坏：
        D_KL(Π_{A_decay} p ‖ p) < D_KL(Π_{A_prosper} p ‖ p)！ -/
theorem R8_control_information_exact_and_asymmetry
    {α : Type*} [Fintype α] [DecidableEq α] (p : FinDist α) :
    (∀ (A : Finset α) (hA : 0 < ∑ x ∈ A, p.prob x),
      FinDist.klDiv (collapse p A hA) p = -Real.log (∑ x ∈ A, p.prob x)) ∧
    (∀ (A_prosper A_decay : Finset α)
       (hP : 0 < ∑ x ∈ A_prosper, p.prob x) (hD : 0 < ∑ x ∈ A_decay, p.prob x),
       (∑ x ∈ A_prosper, p.prob x) < (∑ x ∈ A_decay, p.prob x) →
       FinDist.klDiv (collapse p A_decay hD) p < FinDist.klDiv (collapse p A_prosper hP) p) := by
  have hexact : ∀ (A : Finset α) (hA : 0 < ∑ x ∈ A, p.prob x),
      FinDist.klDiv (collapse p A hA) p = -Real.log (∑ x ∈ A, p.prob x) := by
    intro A hA
    set mass := ∑ x ∈ A, p.prob x
    unfold FinDist.klDiv
    have hterm : ∀ x : α, (collapse p A hA).prob x * Real.log ((collapse p A hA).prob x / p.prob x) =
        if x ∈ A then (p.prob x / mass) * (-Real.log mass) else 0 := by
      intro x
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte]
        have hcol : (collapse p A hA).prob x = p.prob x / mass := by simp [collapse, hx, mass]
        rw [hcol]
        by_cases hpx : p.prob x = 0
        · simp [hpx]
        · have hdiv : (p.prob x / mass) / p.prob x = 1 / mass := by
            field_simp [hpx, ne_of_gt hA]; ring
          rw [hdiv, Real.log_div one_ne_zero (ne_of_gt hA), Real.log_one, zero_sub]
      · simp only [hx, ↓reduceIte]
        have hcol : (collapse p A hA).prob x = 0 := by simp [collapse, hx]
        rw [hcol, zero_mul]
    simp_rw [hterm]
    have hfilt : ∑ x : α, (if x ∈ A then (p.prob x / mass) * (-Real.log mass) else 0) =
        ∑ x ∈ A, (p.prob x / mass) * (-Real.log mass) := by
      rw [← Finset.sum_filter]
      congr 1; ext x; simp
    rw [hfilt, ← Finset.sum_mul, ← Finset.sum_div]
    change (mass / mass) * (-Real.log mass) = -Real.log mass
    rw [div_self (ne_of_gt hA), one_mul]
  refine ⟨hexact, ?_⟩
  intro A_prosper A_decay hP hD hlt
  rw [hexact A_prosper hP, hexact A_decay hD]
  have hlog : Real.log (∑ x ∈ A_prosper, p.prob x) < Real.log (∑ x ∈ A_decay, p.prob x) :=
    Real.log_lt_log hP hlt
  linarith

end ProbabilityCloudStrict.RevisedAxioms
