import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ProbabilityCloudStrict.Ch1_Foundations

/-!
# V9.0 学术终版闭环形式化定理集 (`V90_ClosureTheorems`)

本模块补全《概率云演化论》最终学术归档版（V8.0/V9.0 Academic Release）的最后 7 条关键闭环定理，
将全库严格机检定理总数由 73 条推进至 **80 条**（全部 0 `sorry`、0 自定义 `axiom`）：

1. `finite_time_discrete_gronwall_convergence`（定理 5.2-B · 有限时间离散格朗沃尔轨道收敛界）：
   对含二阶局域截断误差 $(M/2)\sigma^2\Delta t$ 的离散广义—狭义轨道偏差递推，严证精确闭式与指数包络界；
2. `finite_time_gronwall_vanishes_as_variance_zero`（推论 5.2-B · 有限时间轨道 $O(\sigma^2)$ 一致归零定理）：
   固定任意有限视界 $T = n\Delta t$ 且初值对齐时，显式构造 $\delta(\varepsilon)>0$ 证得 $\sigma\to 0\implies e_n\to 0$；
3. `T5_civilization_synergy_phase_threshold`（定理 3.5 / T5 · 文明协同双稳态相变阈值定理）：
   对集体协同序参量三次相变流 $\dot\eta = r\eta(\eta-\eta_c)(1-\eta)$ 严证三不动点、亚临界解体与超临界自放大；
4. `truth_degree_invariance_and_window_monotonicity`（定理 3.2-B · 真理度时间窗有界性、不变判据与单调性）：
   对时间窗真理度 $\mathcal{T}(M; T_w, \mathcal{D}) = 1 - \frac{1}{T_w}\sum e(t)$ 严证 $[0,1]$ 界、恒为 1 当且仅当零误差不变量及误差支配严格单调性；
5. `falsification_firewall_isolation`（MIC-1..4 双层证伪防火墙逻辑绝缘定理）：
   在抽象跨书逻辑模型空间中严证：具体第一部物理实现遭实验证伪（$\neg\text{Book1Specific}$）与第二部核心动力学成立（$\text{Book2Core}$）严格逻辑相容；
6. `landauer_k_step_erasure_lower_bound`（第 1/5 章 · $k$ 步不可逆坍缩兰道尔累计耗散下界定理）：
   由对数乘积恒等式严证多步贝叶斯剪枝的总排热下界 $-k_B T \ln(\prod p_i)$ 及非平凡剪枝严格正耗散；
7. `bhattacharyya_overlap_bounds_and_identity`（第 2 章 · 归一化巴氏文明协同重合度紧界定理）：
   为替代连续高斯负微分熵病理引入的离散巴氏重合度 $BC(p,q)=\sum_x\sqrt{p(x)q(x)}$ 严证 $0\le BC(p,q)\le 1$、自重合恒为 1 及正交归零。
-/

namespace ProbabilityCloudStrict.V90

open BigOperators Finset ProbabilityCloudStrict.Ch1

-- ============================================================================
-- § 1. 定理 5.2-B：有限时间离散格朗沃尔轨道收敛界与 O(σ²) 一致归零
-- ============================================================================

/-- 定理 5.2-B（有限时间离散格朗沃尔轨道收敛界）：
    若广义概率云与狭义确定性极限的轨道误差序列满足单步递推
    $e_{k+1} \le (1 + L\Delta t) e_k + \frac{M}{2}\sigma^2\Delta t$（$L>0,\ \Delta t>0,\ M\ge 0,\ \sigma\ge 0$），
    则对任意步数 $n\in\mathbb{N}$ 同时成立精确几何界与指数格朗沃尔包络：
    $$e_n \le (1+L\Delta t)^n e_0 + \frac{M\sigma^2}{2L}\bigl((1+L\Delta t)^n - 1\bigr)
          \le e^{n L\Delta t} e_0 + \frac{M\sigma^2}{2L}\bigl(e^{n L\Delta t} - 1\bigr).$$ -/
theorem finite_time_discrete_gronwall_convergence
    (e : ℕ → ℝ) (L dt M σ : ℝ)
    (hL : 0 < L) (hdt : 0 < dt) (hM : 0 ≤ M)
    (he0 : 0 ≤ e 0)
    (hstep : ∀ k, e (k + 1) ≤ (1 + L * dt) * e k + (M / 2) * σ ^ 2 * dt) :
    ∀ n,
      e n ≤ (1 + L * dt) ^ n * e 0 + (M * σ ^ 2 / (2 * L)) * ((1 + L * dt) ^ n - 1) ∧
      e n ≤ Real.exp (n * (L * dt)) * e 0 +
            (M * σ ^ 2 / (2 * L)) * (Real.exp (n * (L * dt)) - 1) := by
  have hLdt_pos : 0 < L * dt := mul_pos hL hdt
  have hr_nonneg : 0 ≤ 1 + L * dt := by linarith
  have h1 : ∀ n, e n ≤ (1 + L * dt) ^ n * e 0 +
      (M * σ ^ 2 / (2 * L)) * ((1 + L * dt) ^ n - 1) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ k ih =>
      have hmul : (1 + L * dt) * e k ≤
          (1 + L * dt) * ((1 + L * dt) ^ k * e 0 +
            (M * σ ^ 2 / (2 * L)) * ((1 + L * dt) ^ k - 1)) :=
        mul_le_mul_of_nonneg_left ih hr_nonneg
      have hcomb := le_trans (hstep k) (add_le_add_right hmul _)
      have hident :
          (1 + L * dt) * ((1 + L * dt) ^ k * e 0 +
            (M * σ ^ 2 / (2 * L)) * ((1 + L * dt) ^ k - 1)) +
            (M / 2) * σ ^ 2 * dt =
          (1 + L * dt) ^ (k + 1) * e 0 +
            (M * σ ^ 2 / (2 * L)) * ((1 + L * dt) ^ (k + 1) - 1) := by
        have hLne : L ≠ 0 := ne_of_gt hL
        rw [pow_succ']
        field_simp [hLne]
        ring
      linarith
  intro n
  refine ⟨h1 n, ?_⟩
  have h_le_exp : 1 + L * dt ≤ Real.exp (L * dt) := by
    linarith [Real.add_one_le_exp (L * dt)]
  have h_pow_le : (1 + L * dt) ^ n ≤ Real.exp (n * (L * dt)) := by
    have hpow := pow_le_pow_left₀ hr_nonneg h_le_exp n
    rwa [← Real.exp_nat_mul] at hpow
  have hc_nonneg : 0 ≤ M * σ ^ 2 / (2 * L) := by positivity
  have hterm1 : (1 + L * dt) ^ n * e 0 ≤ Real.exp (n * (L * dt)) * e 0 :=
    mul_le_mul_of_nonneg_right h_pow_le he0
  have hterm2 : (M * σ ^ 2 / (2 * L)) * ((1 + L * dt) ^ n - 1) ≤
      (M * σ ^ 2 / (2 * L)) * (Real.exp (n * (L * dt)) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
  linarith [h1 n]

/-- 推论 5.2-B（有限时间轨道 O(σ²) 一致归零定理）：
    在初值完全对齐（$e_0 = 0$）条件下，对任意固定有限步数 $n$ 与任意精度 $\varepsilon > 0$，
    显式存在 $\delta > 0$，使得只要 $0 \le \sigma < \delta$ 即有 $e_n < \varepsilon$。 -/
theorem finite_time_gronwall_vanishes_as_variance_zero
    (n : ℕ) (L dt M ε : ℝ)
    (hL : 0 < L) (hdt : 0 < dt) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e : ℕ → ℝ) (σ : ℝ),
        0 ≤ σ → σ < δ → e 0 = 0 →
        (∀ k, e (k + 1) ≤ (1 + L * dt) * e k + (M / 2) * σ ^ 2 * dt) →
        e n < ε := by
  set C : ℝ := (M / (2 * L)) * (Real.exp (n * (L * dt)) - 1)
  have h_exp_ge_one : 1 ≤ Real.exp (n * (L * dt)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity) (by linarith)
  have hC1_pos : 0 < C + 1 := by linarith
  refine ⟨Real.sqrt (ε / (C + 1)), Real.sqrt_pos.mpr (div_pos hε hC1_pos), ?_⟩
  intro e σ hσ hσ_lt he0 hstep
  have hbound := (finite_time_discrete_gronwall_convergence e L dt M σ hL hdt hM
    (by linarith) hstep n).2
  rw [he0, mul_zero, zero_add] at hbound
  have hC_eq : (M * σ ^ 2 / (2 * L)) * (Real.exp (n * (L * dt)) - 1) = C * σ ^ 2 := by
    simp only [C]
    ring
  rw [hC_eq] at hbound
  have hσ2_lt : σ ^ 2 < ε / (C + 1) := by
    have hsq : σ ^ 2 < (Real.sqrt (ε / (C + 1))) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (le_of_lt (div_pos hε hC1_pos))] at hsq
  have hmul_lt : (C + 1) * σ ^ 2 < ε := by
    have := mul_lt_mul_of_pos_left hσ2_lt hC1_pos
    have hne : C + 1 ≠ 0 := ne_of_gt hC1_pos
    field_simp [hne] at this
    linarith
  have hle_plus : C * σ ^ 2 ≤ (C + 1) * σ ^ 2 := by nlinarith
  linarith

-- ============================================================================
-- § 2. 定理 3.5 / T5：文明协同双稳态相变阈值定理
-- ============================================================================

/-- 群体协同序参量三次双稳态流：$\dot\eta = r\eta(\eta - \eta_c)(1 - \eta)$ -/
def civilizationFlow (r ηc η : ℝ) : ℝ :=
  r * η * (η - ηc) * (1 - η)

/-- 定理 3.5 / T5（文明协同双稳态相变阈值定理）：
    在耦合率 $r > 0$ 与临界协同阈值 $0 < \eta_c < 1$ 下：
    (1) 三不动点：无序态 $\eta=0$、临界鞍点 $\eta=\eta_c$、文明相干态 $\eta=1$；
    (2) 亚临界坍缩：凡 $0 < \eta < \eta_c$ 必有 $\dot\eta < 0$（协同度自发退化回碎片化）；
    (3) 超临界自放大：凡 $\eta_c < \eta < 1$ 必有 $\dot\eta > 0$（跨过相变阈值后共振自发拉升至文明态）。 -/
theorem T5_civilization_synergy_phase_threshold
    (r ηc : ℝ) (hr : 0 < r) (hηc_pos : 0 < ηc) (hηc_lt : ηc < 1) :
    (civilizationFlow r ηc 0 = 0 ∧
     civilizationFlow r ηc ηc = 0 ∧
     civilizationFlow r ηc 1 = 0) ∧
    (∀ η, 0 < η → η < ηc → civilizationFlow r ηc η < 0) ∧
    (∀ η, ηc < η → η < 1 → 0 < civilizationFlow r ηc η) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold civilizationFlow; ring
  · unfold civilizationFlow; ring
  · unfold civilizationFlow; ring
  · intro η h0 hlt
    unfold civilizationFlow
    have h1 : 0 < r * η := mul_pos hr h0
    have h2 : η - ηc < 0 := by linarith
    have h3 : 0 < 1 - η := by linarith
    have h12 : r * η * (η - ηc) < 0 := mul_neg_of_pos_of_neg h1 h2
    exact mul_neg_of_neg_of_pos h12 h3
  · intro η hgt h1
    unfold civilizationFlow
    have hη_pos : 0 < η := by linarith
    have ha : 0 < r * η := mul_pos hr hη_pos
    have hb : 0 < η - ηc := by linarith
    have hc : 0 < 1 - η := by linarith
    exact mul_pos (mul_pos ha hb) hc

-- ============================================================================
-- § 3. 定理 3.2-B：真理度跨时间窗有界性、不变量恒等判据与严格单调性
-- ============================================================================

/-- 时间窗真理度 $\mathcal{T}(M; T_w, \mathcal{D}) = 1 - \frac{1}{T_w}\sum_{t < T_w} e(t)$ -/
noncomputable def truthDegree (T : ℕ) (e : Fin T → ℝ) : ℝ :=
  1 - (∑ t : Fin T, e t) / (T : ℝ)

/-- 定理 3.2-B（真理度时间窗稳定性与不变判据定理）：
    设时间窗长度 $T_w \ge 1$ 且每步预测误差 $e(t) \in [0, 1]$，则：
    (1) 有界性：$0 \le \mathcal{T}(M; T_w, \mathcal{D}) \le 1$；
    (2) 时间不变量充要判据：$\mathcal{T} = 1 \iff \forall t,\ e(t) = 0$；
    (3) 误差支配单调性：若模型 $M_1$ 处处误差不高于 $M_2$，则 $\mathcal{T}(M_1) \ge \mathcal{T}(M_2)$，
        且只要在任意单窗严格更优，真理度即严格更高。 -/
theorem truth_degree_invariance_and_window_monotonicity
    (T : ℕ) (hT : 0 < T) (e e₁ e₂ : Fin T → ℝ)
    (he : ∀ t, 0 ≤ e t ∧ e t ≤ 1)
    (hdom : ∀ t, e₁ t ≤ e₂ t) :
    (0 ≤ truthDegree T e ∧ truthDegree T e ≤ 1) ∧
    (truthDegree T e = 1 ↔ ∀ t, e t = 0) ∧
    (truthDegree T e₂ ≤ truthDegree T e₁) ∧
    ((∃ t₀, e₁ t₀ < e₂ t₀) → truthDegree T e₂ < truthDegree T e₁) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_nonneg : 0 ≤ ∑ t : Fin T, e t :=
    Finset.sum_nonneg (fun t _ => (he t).1)
  have hsum_le_T : ∑ t : Fin T, e t ≤ (T : ℝ) := by
    calc ∑ t : Fin T, e t ≤ ∑ _t : Fin T, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => (he t).2)
      _ = (T : ℝ) := by simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold truthDegree
    have hdiv : (∑ t : Fin T, e t) / (T : ℝ) ≤ 1 := (div_le_one hT_pos).mpr hsum_le_T
    linarith
  · unfold truthDegree
    have hdiv : 0 ≤ (∑ t : Fin T, e t) / (T : ℝ) := div_nonneg hsum_nonneg (le_of_lt hT_pos)
    linarith
  · unfold truthDegree
    constructor
    · intro heq
      have hdiv0 : (∑ t : Fin T, e t) / (T : ℝ) = 0 := by linarith
      have hsum0 : ∑ t : Fin T, e t = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hT_pos)
      intro t
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (he i).1)).mp hsum0 t (Finset.mem_univ t)
    · intro hall
      have hsum0 : ∑ t : Fin T, e t = 0 := Finset.sum_eq_zero (fun t _ => hall t)
      simp [hsum0]
  · unfold truthDegree
    have hs : ∑ t : Fin T, e₁ t ≤ ∑ t : Fin T, e₂ t :=
      Finset.sum_le_sum (fun t _ => hdom t)
    have hdiv : (∑ t : Fin T, e₁ t) / (T : ℝ) ≤ (∑ t : Fin T, e₂ t) / (T : ℝ) :=
      div_le_div_of_nonneg_right hs (le_of_lt hT_pos)
    linarith
  · intro ⟨t₀, hlt⟩
    unfold truthDegree
    have hs : ∑ t : Fin T, e₁ t < ∑ t : Fin T, e₂ t :=
      Finset.sum_lt_sum (fun t _ => hdom t) ⟨t₀, Finset.mem_univ t₀, hlt⟩
    have hdiv : (∑ t : Fin T, e₁ t) / (T : ℝ) < (∑ t : Fin T, e₂ t) / (T : ℝ) :=
      div_lt_div_of_pos_right hs hT_pos
    linarith

-- ============================================================================
-- § 4. MIC-1..4 双层证伪防火墙逻辑绝缘定理
-- ============================================================================

/-- 跨三部曲逻辑接口世界签名：
    - `layerAMath`：本书 Layer A 数学内核成立；
    - `abstractMIC`：抽象微宏观接口契约 MIC-1..4 成立（可由任意满足热力学与退相干的底层理论实现）；
    - `book1Specific`：第一部《连续本体因果生长框架（v2.0）》具体物理参数实现成立；
    - `book2Core`：第二部《概率云演化论》广义演化动力学主体成立。 -/
structure CrossBookWorld where
  layerAMath : Prop
  abstractMIC : Prop
  book1Specific : Prop
  book2Core : Prop

/-- 双层接口架构规范：第一部具体实现蕴含抽象接口 MIC；Layer A 与抽象接口共同支撑第二部主体 -/
def FirewallSpec (W : CrossBookWorld) : Prop :=
  (W.book1Specific → W.abstractMIC) ∧ (W.layerAMath ∧ W.abstractMIC → W.book2Core)

/-- 双层证伪防火墙逻辑绝缘定理（MIC-1..4）：
    (1) 一脉相承一致性：存在第一部与第二部同时成立的相容世界；
    (2) 证伪绝缘性：存在满足架构规范且**第一部具体实现遭实验证伪**（`¬book1Specific`），
        但抽象接口与第二部动力学主体依然完全成立的世界；
    (3) 非蕴含性：第二部主体成立绝不在逻辑上强行绑架第一部具体物理猜想。 -/
theorem falsification_firewall_isolation :
    (∃ W : CrossBookWorld, FirewallSpec W ∧ W.book1Specific ∧ W.book2Core) ∧
    (∃ W : CrossBookWorld, FirewallSpec W ∧ ¬ W.book1Specific ∧ W.abstractMIC ∧ W.book2Core) ∧
    ¬ (∀ W : CrossBookWorld, FirewallSpec W → W.book2Core → W.book1Specific) := by
  let wBoth : CrossBookWorld := ⟨True, True, True, True⟩
  let wInsulated : CrossBookWorld := ⟨True, True, False, True⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨wBoth, ⟨fun _ => trivial, fun _ => trivial⟩, trivial, trivial⟩
  · refine ⟨wInsulated, ⟨fun h => False.elim h, fun _ => trivial⟩, id, trivial, trivial⟩
  · intro hall
    exact hall wInsulated ⟨fun h => False.elim h, fun _ => trivial⟩ trivial

-- ============================================================================
-- § 5. 第 1/5 章：k 步不可逆选择坍缩的兰道尔累计耗散下界定理
-- ============================================================================

/-- k 步不可逆选择坍缩兰道尔累计耗散下界定理：
    设系统经历 $k$ 次贝叶斯投影/剪枝，第 $i$ 步存活先验质量 $p_i \in (0, 1]$，热库能标 $k_B T > 0$，
    每步实际排热 $q_i \ge -k_B T \ln p_i$。则总排热满足：
    (1) $0 \le -k_B T \ln\!\bigl(\prod_{i=1}^k p_i\bigr) \le \sum_{i=1}^k q_i$；
    (2) 只要存在至少一步发生了实质性剪枝（$p_{i_0} < 1$），总耗散热量严格为正（$\sum q_i > 0$）。 -/
theorem landauer_k_step_erasure_lower_bound
    (k : ℕ) (kBT : ℝ) (p q : Fin k → ℝ)
    (hkBT : 0 < kBT)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hstep : ∀ i, -kBT * Real.log (p i) ≤ q i) :
    (0 ≤ -kBT * Real.log (∏ i : Fin k, p i) ∧
     -kBT * Real.log (∏ i : Fin k, p i) ≤ ∑ i : Fin k, q i) ∧
    ((∃ i₀, p i₀ < 1) → 0 < ∑ i : Fin k, q i) := by
  have hprod_ne : ∀ i ∈ (Finset.univ : Finset (Fin k)), p i ≠ 0 :=
    fun i _ => ne_of_gt (hp i).1
  have hlog_prod : Real.log (∏ i : Fin k, p i) = ∑ i : Fin k, Real.log (p i) :=
    Real.log_prod (s := Finset.univ) (f := p) hprod_ne
  have hlog_nonpos : ∀ i, Real.log (p i) ≤ 0 :=
    fun i => Real.log_nonpos (le_of_lt (hp i).1) (hp i).2
  have hsum_log_nonpos : ∑ i : Fin k, Real.log (p i) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => hlog_nonpos i)
  have hstep_sum : -kBT * (∑ i : Fin k, Real.log (p i)) ≤ ∑ i : Fin k, q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hstep i)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hlog_prod]
    nlinarith
  · rw [hlog_prod]
    exact hstep_sum
  · intro ⟨i₀, hlt⟩
    have hlog_neg : Real.log (p i₀) < 0 := Real.log_neg (hp i₀).1 hlt
    have hsum_neg : ∑ i : Fin k, Real.log (p i) < 0 := by
      have hle := Finset.sum_lt_sum (s := Finset.univ)
        (f := fun i => Real.log (p i)) (g := fun _ => (0 : ℝ))
        (fun i _ => hlog_nonpos i) ⟨i₀, Finset.mem_univ i₀, hlog_neg⟩
      simpa using hle
    nlinarith

-- ============================================================================
-- § 6. 第 2 章：归一化巴氏文明协同重合度（H_civ）紧界与恒等判据
-- ============================================================================

/-- 有限离散概率云的巴氏重合度（Bhattacharyya Coefficient）：$BC(p,q)=\sum_x\sqrt{p(x)q(x)}$ -/
noncomputable def bhattacharyya {α : Type*} [Fintype α] (p q : FinDist α) : ℝ :=
  ∑ x : α, Real.sqrt (p.prob x * q.prob x)

/-- 巴氏文明协同重合度严格界、自重合恒等与正交归零定理：
    (1) $0 \le BC(p, q) \le 1$（彻底根治连续高斯微分熵可为负引发的指标崩塌）；
    (2) 完美同频自重合：$BC(p, p) = 1$；
    (3) 支撑集互斥正交：若 $\forall x,\ p(x)q(x)=0$，则 $BC(p, q) = 0$。 -/
theorem bhattacharyya_overlap_bounds_and_identity
    {α : Type*} [Fintype α] (p q : FinDist α) :
    (0 ≤ bhattacharyya p q ∧ bhattacharyya p q ≤ 1) ∧
    bhattacharyya p p = 1 ∧
    ((∀ x, p.prob x * q.prob x = 0) → bhattacharyya p q = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold bhattacharyya
    exact Finset.sum_nonneg (fun x _ => Real.sqrt_nonneg _)
  · unfold bhattacharyya
    have hamgm : ∀ x : α, Real.sqrt (p.prob x * q.prob x) ≤ (p.prob x + q.prob x) / 2 := by
      intro x
      have hp0 := p.nonneg x
      have hq0 := q.nonneg x
      rw [Real.sqrt_mul hp0]
      have hsq : 0 ≤ (Real.sqrt (p.prob x) - Real.sqrt (q.prob x)) ^ 2 := sq_nonneg _
      have hsp := Real.sq_sqrt hp0
      have hsqq := Real.sq_sqrt hq0
      nlinarith
    calc ∑ x : α, Real.sqrt (p.prob x * q.prob x)
        ≤ ∑ x : α, (p.prob x + q.prob x) / 2 := Finset.sum_le_sum (fun x _ => hamgm x)
      _ = ((∑ x : α, p.prob x) + (∑ x : α, q.prob x)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := by rw [p.sum_one, q.sum_one]; norm_num
  · unfold bhattacharyya
    have hdiag : ∀ x : α, Real.sqrt (p.prob x * p.prob x) = p.prob x :=
      fun x => Real.sqrt_mul_self (p.nonneg x)
    simp_rw [hdiag]
    exact p.sum_one
  · intro horth
    unfold bhattacharyya
    apply Finset.sum_eq_zero
    intro x _
    rw [horth x, Real.sqrt_zero]

end ProbabilityCloudStrict.V90
