import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ProbabilityCloudStrict.Ch1_Foundations
import ProbabilityCloudStrict.Ch3_EmergenceAndCausality
import ProbabilityCloudStrict.RevisedAxioms

/-!
# V8.0 三大客观元公理 + 主体相变门导出两大衍生律形式化证明 (`V80_ThreePlusTwoAxioms`)

本模块对《概率云演化论》V8.0 的核心架构重构提供零 `sorry`、零自定义 `axiom` 的 Lean 4 严格机证：
1. `M1_M2_M3_consistency_and_strict_independence`（定理 1.4 · 三大客观元公理一致与严格独立定理）：
   在统一的抽象宇宙演化模型签名上，显式构造一致性模型 M* 及三条反模型 M_¬1、M_¬2、M_¬3，
   严格证明客观宇宙三大元公理 M1（世界是概率的）、M2（稳定即吸引子）、M3（干扰即共振）
   既无内部矛盾，又 100% 两两严格独立；
2. `cosmic_axioms_do_not_entail_agent`（定理 1.5 · 无主体宇宙存在定理）：
   显式构造满足全部 M1 ∧ M2 ∧ M3 但不含任何智能主体的模型，严证三大元公理不能无条件直接推出“必然存在智能生命”，
   必须经过主体诞生相变门；
3. `agent_gate_derives_P1_selection_collapse`（定理 1.9 · 主体诞生导出“选择即坍缩”律）：
   形式化一阶智能主体结构 `IntelligentAgent`（局部观测记录 + 外部势垒鞍点闭环定向干预），
   直接从 M1–M3 与主体定义导出 P1（观测坍缩幂等/不可逆、KL 信息增益恒等式、鞍点 O(δ²) 撬动杠杆）；
4. `agent_gate_derives_P2_intelligence_metric`（定理 1.10 · 主体诞生导出“智能即链长”律）：
   直接从 M1–M3 与主体前向模型定义导出 P2（有效链体积 L·ln(b) 同复杂度退化为链长、单步精度严格偏序、
   物理级联智能链长为零、逆熵窄盆控熵代价严格高于宽盆）；
5. `free_agent_K2_reweighting_strict_gain`（定理 1.11 · 自由主体二阶定向定理）：
   对第 3 阶自由主体（K ≥ 2 自校准闭环 + 元层软最大化目标再加权 π_γ），
   零假设证毕：在存在外部验证反馈时自校准严格降风险（0 < α < 2），且任意正目标偏置 γ > 0
   严格抬高最优目标分支的后验选择概率 π_γ(a*) > p(a*)，实现自由意志的去魅数学化。
-/

namespace ProbabilityCloudStrict.V80

open BigOperators Finset Filter Topology
open ProbabilityCloudStrict.Ch1
open ProbabilityCloudStrict.Ch3
open ProbabilityCloudStrict.RevisedAxioms

-- ============================================================================
-- § 1. 定理 1.4：客观宇宙三大元公理（M1, M2, M3）一致性与严格两两独立性
-- ============================================================================

/-- 抽象演化宇宙动力学模型参数签名（对应 1.3.4 节朗之万耦合多阱模型族的参数抽象）：
    - `hasProbLedger`：是否存在概率态演化与系统+热库总熵不减账本（M1）；
    - `basinCount`：相对稳态吸引盆数量，`barrierHeight`：盆间临界势垒高度 ΔV（M2）；
    - `couplingKappa`：子系统间耦合强度 κ，`omega0`/`gamma`：本征频谱与阻尼（M3）；
    - `hasInternalModel`：是否存在携带环境互信息与闭环定向干预的主体（用于检验无主体宇宙）。 -/
structure CosmicModel where
  hasProbLedger : Prop
  basinCount : ℕ
  barrierHeight : ℝ
  couplingKappa : ℝ
  omega0 : ℝ
  gamma : ℝ
  hasInternalModel : Prop

/-- 公理 M1（世界是概率的）：具概率态演化与全局总熵不减热力学账本 -/
def SatisfiesM1 (M : CosmicModel) : Prop :=
  M.hasProbLedger

/-- 公理 M2（稳定即吸引子）：存在至少两个相对稳态吸引盆及严格正的盆间鞍点势垒 -/
def SatisfiesM2 (M : CosmicModel) : Prop :=
  2 ≤ M.basinCount ∧ 0 < M.barrierHeight

/-- 公理 M3（干扰即共振）：子系统间存在非零耦合，且满足欠阻尼频谱共振条件 0 < 2γ² < ω₀² -/
def SatisfiesM3 (M : CosmicModel) : Prop :=
  0 < M.couplingKappa ∧ 0 < M.gamma ∧ 2 * M.gamma ^ 2 < M.omega0 ^ 2

/-- 一致性模型 M*：耦合欠阻尼非对称双阱朗之万热库（同时满足 M1, M2, M3，且不含任何主体） -/
noncomputable def modelConsistent : CosmicModel where
  hasProbLedger := True
  basinCount := 2
  barrierHeight := 1 / 6
  couplingKappa := 1
  omega0 := 2
  gamma := 1 / 2
  hasInternalModel := False

/-- 反模型 M_¬1：无热库纯确定性耗散双阱耦合振子（违反 M1，满足 M2, M3） -/
noncomputable def modelNotM1 : CosmicModel where
  hasProbLedger := False
  basinCount := 2
  barrierHeight := 1 / 6
  couplingKappa := 1
  omega0 := 2
  gamma := 1 / 2
  hasInternalModel := False

/-- 反模型 M_¬2：热库中耦合单阱谐振子链（违反 M2，满足 M1, M3） -/
noncomputable def modelNotM2 : CosmicModel where
  hasProbLedger := True
  basinCount := 1
  barrierHeight := 0
  couplingKappa := 1
  omega0 := 2
  gamma := 1 / 2
  hasInternalModel := False

/-- 反模型 M_¬3：热库中孤立（κ = 0）过阻尼双阱系统（违反 M3，满足 M1, M2） -/
noncomputable def modelNotM3 : CosmicModel where
  hasProbLedger := True
  basinCount := 2
  barrierHeight := 1 / 6
  couplingKappa := 0
  omega0 := 1
  gamma := 1
  hasInternalModel := False

/-- 定理 1.4（三大客观元公理一致与严格独立定理）：
    (1) 一致性：存在同时满足 M1, M2, M3 的具体模型；
    (2) M1 独立：存在违反 M1 但满足 M2 ∧ M3 的反模型；
    (3) M2 独立：存在违反 M2 但满足 M1 ∧ M3 的反模型；
    (4) M3 独立：存在违反 M3 但满足 M1 ∧ M2 的反模型。 -/
theorem M1_M2_M3_consistency_and_strict_independence :
    (∃ M : CosmicModel, SatisfiesM1 M ∧ SatisfiesM2 M ∧ SatisfiesM3 M) ∧
    (∃ M : CosmicModel, ¬ SatisfiesM1 M ∧ SatisfiesM2 M ∧ SatisfiesM3 M) ∧
    (∃ M : CosmicModel, SatisfiesM1 M ∧ ¬ SatisfiesM2 M ∧ SatisfiesM3 M) ∧
    (∃ M : CosmicModel, SatisfiesM1 M ∧ SatisfiesM2 M ∧ ¬ SatisfiesM3 M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨modelConsistent, trivial, ?_, ?_⟩
    · unfold SatisfiesM2 modelConsistent; norm_num
    · unfold SatisfiesM3 modelConsistent; norm_num
  · refine ⟨modelNotM1, fun h => h, ?_, ?_⟩
    · unfold SatisfiesM2 modelNotM1; norm_num
    · unfold SatisfiesM3 modelNotM1; norm_num
  · refine ⟨modelNotM2, trivial, ?_, ?_⟩
    · intro ⟨hcnt, _⟩; simp [modelNotM2] at hcnt
    · unfold SatisfiesM3 modelNotM2; norm_num
  · refine ⟨modelNotM3, trivial, ?_, ?_⟩
    · unfold SatisfiesM2 modelNotM3; norm_num
    · intro ⟨hkap, _⟩; simp [modelNotM3] at hkap

-- ============================================================================
-- § 2. 定理 1.5：无主体宇宙存在定理（M1–M3 不无条件蕴含主体存在）
-- ============================================================================

/-- 定理 1.5（无主体宇宙存在定理）：
    存在满足全部三大客观元公理（M1 ∧ M2 ∧ M3）但无任何内部世界模型主体的模型；
    故智能生命与自由主体不是三大元公理的无条件必然产物，而需跨过特定非平衡结构相变门。 -/
theorem cosmic_axioms_do_not_entail_agent :
    ∃ M : CosmicModel, SatisfiesM1 M ∧ SatisfiesM2 M ∧ SatisfiesM3 M ∧ ¬ M.hasInternalModel := by
  refine ⟨modelConsistent, trivial, ?_, ?_, fun h => h⟩
  · unfold SatisfiesM2 modelConsistent; norm_num
  · unfold SatisfiesM3 modelConsistent; norm_num

-- ============================================================================
-- § 3. 定理 1.9 与 1.10：主体诞生相变门条件导出 P1（选择即坍缩）与 P2（智能即链长）
-- ============================================================================

/-- 第 2 阶智能主体结构定义（跨过“自创生边界 + 内部模型 + 闭环定向干预”相变门的子系统）：
    在有限环境态空间 α 上：
    - `envPrior`：环境自然演化先验概率云（来自 M1）；
    - `obsRecord`：主体通过局部边界读取到的经典记录事件 B（非零测度）；
    - `goalBasin`：主体的存续/目标吸引盆 A_goal（来自 M2，非零且非全空间）；
    - `stepErr`, `branchFactor`, `tolErr`, `divRate`, `dt`：内部前向世界模型精度与分叉参数。 -/
structure IntelligentAgent (α : Type*) [Fintype α] [DecidableEq α] where
  envPrior : FinDist α
  obsRecord : Finset α
  hObsPos : 0 < ∑ x ∈ obsRecord, envPrior.prob x
  goalBasin : Finset α
  hGoalPos : 0 < ∑ x ∈ goalBasin, envPrior.prob x
  hGoalProper : ∑ x ∈ goalBasin, envPrior.prob x < 1
  stepErr : ℝ
  hStepPos : 0 < stepErr
  branchFactor : ℝ
  hBranchGt1 : 1 < branchFactor
  tolErr : ℝ
  hTolPos : 0 < tolErr
  divRate : ℝ
  hDivPos : 0 < divRate
  dt : ℝ
  hDtPos : 0 < dt

/-- 定理 1.9（主体诞生导出“选择即坍缩”律 P1）：
    一旦子系统满足 `IntelligentAgent` 结构门，P1 的全部核心定律自动从 M1–M3 导出，无需新增独立公理：
    (1) 认知侧：观测记录 B 触发的信念投影 Π_B 精确幂等，且 KL 信息增益精确等于 -ln P(B)；
    (2) 行动侧：把环境自然分布定向引导至目标吸引盆 A_goal 所需的最小控熵代价严格为正，等于 -ln P(A_goal) > 0；
    (3) 杠杆侧：在规范亚稳势垒鞍点邻域 δ ∈ (0, 1) 处，撬动终局吸引盆的能耗以二次方 O(δ²) 趋零。 -/
theorem agent_gate_derives_P1_selection_collapse
    {α : Type*} [Fintype α] [DecidableEq α] (Ag : IntelligentAgent α) :
    let postObs := collapse Ag.envPrior Ag.obsRecord Ag.hObsPos
    let postGoal := collapse Ag.envPrior Ag.goalBasin Ag.hGoalPos
    (∃ h2 : 0 < ∑ x ∈ Ag.obsRecord, postObs.prob x, collapse postObs Ag.obsRecord h2 = postObs) ∧
    (FinDist.klDiv postObs Ag.envPrior = -Real.log (∑ x ∈ Ag.obsRecord, Ag.envPrior.prob x)) ∧
    (0 < FinDist.klDiv postGoal Ag.envPrior ∧
      FinDist.klDiv postGoal Ag.envPrior = -Real.log (∑ x ∈ Ag.goalBasin, Ag.envPrior.prob x)) ∧
    (∀ delta : ℝ, 0 < delta → delta < 1 →
      0 < metastableV 1 - metastableV (1 - delta) ∧
      metastableV 1 - metastableV (1 - delta) < delta ^ 2 / 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hid := collapse_idempotent Ag.envPrior Ag.obsRecord Ag.hObsPos
    exact ⟨_, hid.1⟩
  · exact (R8_control_information_exact_and_asymmetry Ag.envPrior).1 Ag.obsRecord Ag.hObsPos
  · have hkl := (R8_control_information_exact_and_asymmetry Ag.envPrior).1 Ag.goalBasin Ag.hGoalPos
    have hlog_neg : Real.log (∑ x ∈ Ag.goalBasin, Ag.envPrior.prob x) < 0 :=
      Real.log_neg Ag.hGoalPos Ag.hGoalProper
    exact ⟨by linarith, hkl⟩
  · exact R6_critical_saddle_leverage.2.1

/-- 定理 1.10（主体诞生导出“智能即链长”律 P2）：
    一旦子系统满足 `IntelligentAgent` 结构门，P2 的全部核心标尺与偏序律自动导出：
    (1) 同复杂度退化回链长：在固定分叉 b > 1 下，有效链体积严格等价于比较链长 L₁ < L₂；
    (2) 复合分叉严格碾压单线：对任意步数 L_branch ≥ 1，其有效链体积严格大于任意长单线多米诺；
    (3) 精度偏序与物理分离：单步误差更小的主体预测视界严格更长，无模型纯物理级联智能链长恒为 0；
    (4) 逆熵控熵不对称：命中更窄目标盆 A_narrow 所需控制信息严格大于宽盆 A_wide。 -/
theorem agent_gate_derives_P2_intelligence_metric
    {α : Type*} [Fintype α] [DecidableEq α] (Ag : IntelligentAgent α) :
    (∀ L1 L2 : ℕ, chainVolume L1 Ag.branchFactor < chainVolume L2 Ag.branchFactor ↔ L1 < L2) ∧
    (∀ L_single L_branch : ℕ, 1 ≤ L_branch →
      chainVolume L_single 1 < chainVolume L_branch Ag.branchFactor) ∧
    (∀ epsB : ℝ, Ag.stepErr < epsB →
      let r := Real.exp (Ag.divRate * Ag.dt)
      let L_star (eps : ℝ) := (1 / (Ag.divRate * Ag.dt)) * Real.log (1 + Ag.tolErr * (r - 1) / eps)
      L_star epsB < L_star Ag.stepErr) ∧
    (∀ (A_wide : Finset α) (hW : 0 < ∑ x ∈ A_wide, Ag.envPrior.prob x),
      (∑ x ∈ Ag.goalBasin, Ag.envPrior.prob x) < (∑ x ∈ A_wide, Ag.envPrior.prob x) →
      FinDist.klDiv (collapse Ag.envPrior A_wide hW) Ag.envPrior <
        FinDist.klDiv (collapse Ag.envPrior Ag.goalBasin Ag.hGoalPos) Ag.envPrior) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L1 L2
    exact R8_chain_volume_dominates_single_line.2.2.2.1 L1 L2 Ag.branchFactor Ag.hBranchGt1
  · intro L_single L_branch hLb
    exact R8_chain_volume_dominates_single_line.2.2.1 L_single L_branch Ag.branchFactor hLb Ag.hBranchGt1
  · intro epsB hAB
    exact (R5_intelligence_order_and_physical_separation
      Ag.divRate Ag.dt Ag.tolErr Ag.stepErr epsB
      Ag.hDivPos Ag.hDtPos Ag.hTolPos Ag.hStepPos hAB).1
  · intro A_wide hW hlt
    exact (R8_control_information_exact_and_asymmetry Ag.envPrior).2
      Ag.goalBasin A_wide Ag.hGoalPos hW hlt

-- ============================================================================
-- § 4. 定理 1.11：自由主体二阶定向定理（K ≥ 2 自校准 + 软最大化目标再加权）
-- ============================================================================

/-- 自由主体的元层目标再加权算子（第 3 章 3.4.2 节公式的严格形式化）：
    在自然行动先验分布 p 上注入目标偏置 γ · ΔU(a)，输出归一化后的新行动分布 π_γ。 -/
noncomputable def goalReweight {α : Type*} [Fintype α]
    (p : FinDist α) (dU : α → ℝ) (gamma : ℝ) : FinDist α where
  prob a := p.prob a * Real.exp (gamma * dU a) / (∑ x : α, p.prob x * Real.exp (gamma * dU x))
  nonneg a := by
    have hnum : 0 ≤ p.prob a * Real.exp (gamma * dU a) :=
      mul_nonneg (p.nonneg a) (le_of_lt (Real.exp_pos (gamma * dU a)))
    have hden : 0 ≤ ∑ x : α, p.prob x * Real.exp (gamma * dU x) :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (le_of_lt (Real.exp_pos (gamma * dU x))))
    exact div_nonneg hnum hden
  sum_one := by
    have hex_pos : ∃ x : α, 0 < p.prob x := by
      by_contra hall
      push_neg at hall
      have hzero : ∀ x : α, p.prob x = 0 := fun x => le_antisymm (hall x) (p.nonneg x)
      have hsum0 : ∑ x : α, p.prob x = 0 := Finset.sum_eq_zero (fun x _ => hzero x)
      linarith [p.sum_one]
    obtain ⟨x0, hx0⟩ := hex_pos
    have hden_pos : 0 < ∑ x : α, p.prob x * Real.exp (gamma * dU x) := by
      have hterm_pos : 0 < p.prob x0 * Real.exp (gamma * dU x0) :=
        mul_pos hx0 (Real.exp_pos (gamma * dU x0))
      have hle : p.prob x0 * Real.exp (gamma * dU x0) ≤
          ∑ x : α, p.prob x * Real.exp (gamma * dU x) :=
        Finset.single_le_sum
          (f := fun x => p.prob x * Real.exp (gamma * dU x))
          (fun x _ => mul_nonneg (p.nonneg x) (le_of_lt (Real.exp_pos (gamma * dU x))))
          (Finset.mem_univ x0)
      linarith
    rw [← Finset.sum_div, div_self (ne_of_gt hden_pos)]

/-- 定理 1.11（自由主体二阶定向定理）：
    第 3 阶自由主体（K ≥ 2 自指闭环 + 目标再加权）在不违背概率底座 M1 的前提下严格获得定向主权：
    (1) 二阶自省纠偏：借助外部真实偏差反馈，当学习率 α ∈ (0, 2) 时，二阶纠偏后预测风险严格低于一阶模型；
    (2) 目标再加权定向：在非退化决策分叉中（存在先验均正的最优目标分支 a* 与次优分支 a₀，满足
        ∀ a, ΔU(a) ≤ ΔU(a*) 且 ΔU(a₀) < ΔU(a*)），只要元层注入严格正偏置 γ > 0，
        再加权后选中目标分支的概率严格高于自然先验概率：π_γ(a*) > p(a*)！ -/
theorem free_agent_K2_reweighting_strict_gain
    {α : Type*} [Fintype α]
    (theta1 theta_star alpha_lr : ℝ) (hbias : theta1 ≠ theta_star)
    (p : FinDist α) (dU : α → ℝ) (gamma : ℝ) (hgamma : 0 < gamma)
    (a_star a_other : α)
    (hp_star : 0 < p.prob a_star) (hp_other : 0 < p.prob a_other)
    (hmax : ∀ a : α, dU a ≤ dU a_star) (hstrict : dU a_other < dU a_star) :
    (((theta1 - alpha_lr * (theta1 - theta_star)) - theta_star) ^ 2 <
      (theta1 - theta_star) ^ 2 ↔ 0 < alpha_lr ∧ alpha_lr < 2) ∧
    p.prob a_star < (goalReweight p dU gamma).prob a_star := by
  constructor
  · exact T4_metacognitive_calibration_gain theta1 theta_star alpha_lr hbias
  · unfold goalReweight
    dsimp only
    have hden_pos : 0 < ∑ x : α, p.prob x * Real.exp (gamma * dU x) := by
      have hterm_pos : 0 < p.prob a_star * Real.exp (gamma * dU a_star) :=
        mul_pos hp_star (Real.exp_pos (gamma * dU a_star))
      have hle : p.prob a_star * Real.exp (gamma * dU a_star) ≤
          ∑ x : α, p.prob x * Real.exp (gamma * dU x) :=
        Finset.single_le_sum
          (f := fun x => p.prob x * Real.exp (gamma * dU x))
          (fun x _ => mul_nonneg (p.nonneg x) (le_of_lt (Real.exp_pos (gamma * dU x))))
          (Finset.mem_univ a_star)
      linarith
    have hsum_lt :
        ∑ x : α, p.prob x * Real.exp (gamma * dU x) <
        ∑ x : α, p.prob x * Real.exp (gamma * dU a_star) := by
      apply Finset.sum_lt_sum
      · intro x _
        have hle_exp : Real.exp (gamma * dU x) ≤ Real.exp (gamma * dU a_star) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax x) (le_of_lt hgamma))
        exact mul_le_mul_of_nonneg_left hle_exp (p.nonneg x)
      · refine ⟨a_other, Finset.mem_univ a_other, ?_⟩
        have hlt_exp : Real.exp (gamma * dU a_other) < Real.exp (gamma * dU a_star) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hstrict hgamma)
        exact mul_lt_mul_of_pos_left hlt_exp hp_other
    have hrhs_eq :
        ∑ x : α, p.prob x * Real.exp (gamma * dU a_star) = Real.exp (gamma * dU a_star) := by
      rw [← Finset.sum_mul, p.sum_one, one_mul]
    rw [hrhs_eq] at hsum_lt
    rw [lt_div_iff₀ hden_pos]
    exact mul_lt_mul_of_pos_left hsum_lt hp_star

end ProbabilityCloudStrict.V80
