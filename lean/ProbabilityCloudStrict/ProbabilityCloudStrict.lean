import ProbabilityCloudStrict.Ch1_Foundations
import ProbabilityCloudStrict.Ch2_ChainAndSynergy
import ProbabilityCloudStrict.Ch3_EmergenceAndCausality
import ProbabilityCloudStrict.Ch4_ComputabilityAndEvolution
import ProbabilityCloudStrict.Ch5_ConvergenceAndAntifragility
import ProbabilityCloudStrict.RevisedAxioms
import ProbabilityCloudStrict.V72_AuditLemmas
import ProbabilityCloudStrict.V80_ThreePlusTwoAxioms
import ProbabilityCloudStrict.V90_ClosureTheorems

/-!
# ProbabilityCloudStrict — 《概率云演化论》全书严格形式化总入口与公理审计模块

本工程对《概率云演化论》第 1–5 章全部可数学形式化定理执行：
- **零 `sorry`**
- **零自定义 `axiom`（彻底消灭空壳 axiom）**
- **零循环假设偷渡**（全方差定律、吉布斯不等式、熵次可加性、福克-普朗克 H-定理、
  SCM 图截断后门调整、Koopman 对偶核空间、O(σ²) 泰勒收敛全部从第一性定义真推出来）
- **显式科学反例审计**（连续微分熵为负反例、等熵 M 主体紧上界 1 - 1/M、纯被动观测不可识别定理、
  四因子乘积不唯一反例、p=0.6 时“≥3次成功”失效反例、“10%”为参数比 α=9β 的证明）
-/
