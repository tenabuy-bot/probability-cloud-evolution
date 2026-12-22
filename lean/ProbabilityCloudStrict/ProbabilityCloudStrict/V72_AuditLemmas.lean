import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import ProbabilityCloudStrict.Ch1_Foundations
import ProbabilityCloudStrict.Ch2_ChainAndSynergy
import ProbabilityCloudStrict.Ch5_ConvergenceAndAntifragility
import ProbabilityCloudStrict.RevisedAxioms

/-!
# V7.2 严格审稿查缺补漏形式化定理集 (`V72_AuditLemmas`)

本模块对《概率云演化论》V7.1 → V7.2 全书严格审稿中发现并补齐的 5 项核心 Layer A 数学缺口进行
零 `sorry`、零自定义 `axiom` 的机器证明：
1. `equal_entropy_synergy_attains_bound`（第 2 章定理 2.2 紧性构造证明：对任意 M ≥ 1 显式构造对角分布达到 η = 1 - 1/M）；
2. `intelligence_profile_partial_order_not_total`（第 2 章命题 2.0：智能剖面向量帕累托偏序且非全序）；
3. `nonuniform_pruning_entropy_increase_counterexample`（第 2、5 章勘误反例：非均匀先验剪枝后香农熵严格上升，而 KL 增益精确等于 -ln(1 - p_f)）；
4. `multilinear_veto_zero_uniqueness`（第 5 章命题 5.3-B：分坐标多重线性 + 一票归零 + 归一化唯一锁死 Q = λ z_G z_R k_C）；
5. `cubic_failure_root_unique_and_bounds`（第 5 章定理 5.5(2)：三次临界方程 p³ + p - 1 = 0 实根唯一、满足 0.6823 < p₃ < 0.6824，且刻画 I(1-p) > 3I(p) ↔ p₃ < p）。
-/

namespace ProbabilityCloudStrict.V72

open ProbabilityCloudStrict.Ch1
open ProbabilityCloudStrict.Ch2
open ProbabilityCloudStrict.Ch5
open ProbabilityCloudStrict.RevisedAxioms

-- ============================================================================
-- § 1. 第 2 章定理 2.2 紧性构造证明：等熵 M 主体协同度精确达到 1 - 1/M
-- ============================================================================

/-- 构造完全锁相/双射分工的对角分布 P_diag ∈ FinDist (Fin M → Bool)：
    仅在全 false 与全 true 两条对角构型上各赋予概率 1/2，其余构型概率为 0。 -/
noncomputable def diagBoolDist (M : ℕ) (hM : 0 < M) : FinDist (Fin M → Bool) where
  prob x := if x = (fun _ => false) ∨ x = (fun _ => true) then (1 / 2 : ℝ) else 0
  nonneg x := by
    by_cases h : x = (fun _ => false) ∨ x = (fun _ => true)
    · simp [h]
    · simp [h]
  sum_one := by
    have hne : (fun _ : Fin M => false) ≠ (fun _ : Fin M => true) := by
      intro h
      have h0 := congrFun h ⟨0, hM⟩
      simp at h0
    have hsplit :
        (∑ x : Fin M → Bool,
          if x = (fun _ => false) ∨ x = (fun _ => true) then (1 / 2 : ℝ) else 0) =
        ∑ x ∈ ({(fun _ => false), (fun _ => true)} : Finset (Fin M → Bool)), (1 / 2 : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    rw [hsplit, Finset.sum_pair hne]
    norm_num

/-- 定理 V7.2-1（第 2 章定理 2.2 等熵紧上界可达性构造证明）：
    对任意群体规模 M ≥ 1，存在合法的等熵有限联合分布 P，使每个成员边缘熵严格等于 ln 2 > 0，
    且归一化总互信息协同度精确达到上界 η(P) = 1 - 1/M。 -/
theorem equal_entropy_synergy_attains_bound (M : ℕ) (hM : 0 < M) :
    ∃ P : FinDist (Fin M → Bool),
      (∀ i : Fin M, (agentMarginal P i).shannonEntropy = Real.log 2) ∧
      synergyEta P = 1 - 1 / (M : ℝ) := by
  refine ⟨diagBoolDist M hM, ?_⟩
  have hne : (fun _ : Fin M => false) ≠ (fun _ : Fin M => true) := by
    intro h
    have h0 := congrFun h ⟨0, hM⟩
    simp at h0
  -- 辅助引理：每个边缘分布在 false 和 true 上均为 1/2
  have hmarg_prob : ∀ (i : Fin M) (b : Bool),
      (agentMarginal (diagBoolDist M hM) i).prob b = 1 / 2 := by
    intro i b
    unfold agentMarginal diagBoolDist
    dsimp only
    have hfilt :
        (∑ x ∈ Finset.univ.filter (fun x : Fin M → Bool => x i = b),
          if x = (fun _ => false) ∨ x = (fun _ => true) then (1 / 2 : ℝ) else 0) =
        ∑ x ∈ ({(fun _ : Fin M => b)} : Finset (Fin M → Bool)), (1 / 2 : ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hxi, (rfl | rfl)⟩
        · cases b <;> simp at hxi ⊢
        · cases b <;> simp at hxi ⊢
      · rintro rfl
        refine ⟨rfl, ?_⟩
        cases b <;> simp
    rw [hfilt, Finset.sum_singleton]
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hmarg_ent : ∀ i : Fin M, (agentMarginal (diagBoolDist M hM) i).shannonEntropy = Real.log 2 := by
    intro i
    unfold FinDist.shannonEntropy
    rw [Fintype.sum_bool, hmarg_prob i true, hmarg_prob i false, hlog_half]
    ring
  have hjoint_ent : (diagBoolDist M hM).shannonEntropy = Real.log 2 := by
    unfold FinDist.shannonEntropy diagBoolDist
    dsimp only
    have hzero_out :
        ∀ x : Fin M → Bool, x ∉ ({(fun _ => false), (fun _ => true)} : Finset (Fin M → Bool)) →
          (if x = (fun _ => false) ∨ x = (fun _ => true) then (1 / 2 : ℝ) else 0) *
            Real.log (if x = (fun _ => false) ∨ x = (fun _ => true) then (1 / 2 : ℝ) else 0) = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hnot : ¬ (x = (fun _ => false) ∨ x = (fun _ => true)) := by
        rintro (h | h)
        · exact hx.1 h
        · exact hx.2 h
      simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ ({(fun _ => false), (fun _ => true)} : Finset (Fin M → Bool)))
        (fun x _ hx => hzero_out x hx)]
    rw [Finset.sum_pair hne]
    simp [hlog_half]
    ring
  refine ⟨hmarg_ent, ?_⟩
  unfold synergyEta
  rw [hjoint_ent]
  simp_rw [hmarg_ent]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  field_simp [hlog2_ne, hM_ne]
  ring

-- ============================================================================
-- § 2. 第 2 章命题 2.0：智能剖面向量的帕累托偏序（且非全序）
-- ============================================================================

/-- 智能剖面向量 (V_pred, C_ctrl) 上的分量帕累托偏序 -/
def intelLE (u v : ℝ × ℝ) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

/-- 定理 V7.2-2（第 2 章命题 2.0）：智能剖面帕累托序是自反、反对称、传递的偏序，且严格不是全序。 -/
theorem intelligence_profile_partial_order_not_total :
    (∀ u, intelLE u u) ∧
    (∀ u v, intelLE u v → intelLE v u → u = v) ∧
    (∀ u v w, intelLE u v → intelLE v w → intelLE u w) ∧
    (∃ u v, ¬ intelLE u v ∧ ¬ intelLE v u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; exact ⟨le_refl _, le_refl _⟩
  · intro ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact Prod.ext (le_antisymm h1 h3) (le_antisymm h2 h4)
  · intro u v w ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨le_trans h1 h3, le_trans h2 h4⟩
  · refine ⟨(1, 0), (0, 1), ?_, ?_⟩
    · intro ⟨h, _⟩; norm_num at h
    · intro ⟨_, h⟩; norm_num at h

-- ============================================================================
-- § 3. 第 2、5 章勘误反例：非均匀先验剪枝后香农熵严格上升，而 KL 增益精确等于 -ln(1 - p_f)
-- ============================================================================

/-- 定理 V7.2-3（非均匀先验支撑集剪枝的熵增反例与 KL 精确守恒）：
    在三态非均匀先验 p = (9/10, 1/20, 1/20) 上排除质量 p_f = 9/10 的第 0 号假设（投影到 B = {1, 2}），
    后验为 (0, 1/2, 1/2)，其香农熵严格大于先验香农熵（证伪“剪枝必降熵”的误用），
    而 KL 信息增益精确等于 -ln(1 - 9/10) = ln 10 > 0。 -/
theorem nonuniform_pruning_entropy_increase_counterexample :
    ∃ (p : FinDist (Fin 3)) (B : Finset (Fin 3)) (hB : 0 < ∑ x ∈ B, p.prob x),
      p.shannonEntropy < (collapse p B hB).shannonEntropy ∧
      FinDist.klDiv (collapse p B hB) p = -Real.log (1 - 9 / 10 : ℝ) := by
  let p : FinDist (Fin 3) :=
    { prob := ![9 / 10, 1 / 20, 1 / 20]
      nonneg := fun i => by fin_cases i <;> norm_num
      sum_one := by simp [Fin.sum_univ_three]; norm_num }
  let B : Finset (Fin 3) := {1, 2}
  have hsumB : ∑ x ∈ B, p.prob x = 1 / 10 := by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [B, Finset.sum_pair h12, p]
    norm_num
  have hB : 0 < ∑ x ∈ B, p.prob x := by rw [hsumB]; norm_num
  refine ⟨p, B, hB, ?_, ?_⟩
  · -- 先计算后验熵 = ln 2
    have hpost_ent : (collapse p B hB).shannonEntropy = Real.log 2 := by
      unfold FinDist.shannonEntropy collapse
      simp only [Fin.sum_univ_three]
      have h0 : (0 : Fin 3) ∉ B := by decide
      have h1 : (1 : Fin 3) ∈ B := by decide
      have h2 : (2 : Fin 3) ∈ B := by decide
      simp only [h0, h1, h2, ↓reduceIte, hsumB]
      change -(0 * Real.log 0 +
        ((1 / 20 : ℝ) / (1 / 10 : ℝ)) * Real.log ((1 / 20 : ℝ) / (1 / 10 : ℝ)) +
        ((1 / 20 : ℝ) / (1 / 10 : ℝ)) * Real.log ((1 / 20 : ℝ) / (1 / 10 : ℝ))) = Real.log 2
      have hhalf : (1 / 20 : ℝ) / (1 / 10 : ℝ) = 1 / 2 := by norm_num
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hhalf, hloghalf]
      ring
    -- 再计算先验熵 < ln 2 ⇔ 0 < 10 ln 2 + 9 ln(9/10) + ln(1/20) = ln(2^10 * (9/10)^9 * (1/20))
    have hprior_ent : p.shannonEntropy =
        -((9 / 10 : ℝ) * Real.log (9 / 10) + (1 / 10 : ℝ) * Real.log (1 / 20)) := by
      unfold FinDist.shannonEntropy
      simp only [Fin.sum_univ_three]
      change -((9 / 10 : ℝ) * Real.log (9 / 10) +
        (1 / 20 : ℝ) * Real.log (1 / 20) +
        (1 / 20 : ℝ) * Real.log (1 / 20)) = _
      ring
    rw [hpost_ent, hprior_ent]
    have hcomb :
        Real.log ((2 : ℝ) ^ 10 * (9 / 10 : ℝ) ^ 9 * (1 / 20 : ℝ)) =
        10 * Real.log 2 + 9 * Real.log (9 / 10) + Real.log (1 / 20) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ 10 * (9 / 10 : ℝ) ^ 9 * (1 / 20 : ℝ) := by norm_num
    have hlog_pos : 0 < 10 * Real.log 2 + 9 * Real.log (9 / 10) + Real.log (1 / 20) := by
      rw [← hcomb]
      exact Real.log_pos hgt1
    linarith
  · -- KL 精确恒等式由 R8(b) 直接导出
    have hkl := (R8_control_information_exact_and_asymmetry p).1 B hB
    rw [hkl, hsumB]
    norm_num

-- ============================================================================
-- § 4. 第 5 章命题 5.3-B：分坐标多重线性 + 一票归零 + 归一化唯一锁死 Q = λ z_G z_R k_C
-- ============================================================================

/-- 定理 V7.2-4（第 5 章命题 5.3-B：四因子乘积唯一性补证）：
    在审计反例 5.3 基础上，一旦额外要求 Q 关于每个坐标分别仿射线性（多重仿射），
    则“一票归零 + 峰值 Q(1,1,1) = λ”唯一且无例外地锁定 Q(z_G, z_R, k_C) = λ z_G z_R k_C。 -/
theorem multilinear_veto_zero_uniqueness
    (Q : ℝ → ℝ → ℝ → ℝ) (lam : ℝ)
    (haff1 : ∀ y z, ∃ a b, ∀ x, Q x y z = a * x + b)
    (haff2 : ∀ x z, ∃ a b, ∀ y, Q x y z = a * y + b)
    (haff3 : ∀ x y, ∃ a b, ∀ z, Q x y z = a * z + b)
    (hzero : ∀ x y z, (x = 0 ∨ y = 0 ∨ z = 0) → Q x y z = 0)
    (hnorm : Q 1 1 1 = lam) :
    ∀ x y z, Q x y z = lam * x * y * z := by
  intro x y z
  obtain ⟨a1, b1, h1⟩ := haff1 y z
  have hb1 : b1 = 0 := by
    have h0 := h1 0
    rw [hzero 0 y z (Or.inl rfl)] at h0
    linarith
  have ha1 : a1 = Q 1 y z := by
    have h1' := h1 1
    linarith
  have hstep1 : Q x y z = Q 1 y z * x := by
    rw [h1 x, ha1, hb1]
    ring
  obtain ⟨a2, b2, h2⟩ := haff2 1 z
  have hb2 : b2 = 0 := by
    have h0 := h2 0
    rw [hzero 1 0 z (Or.inr (Or.inl rfl))] at h0
    linarith
  have ha2 : a2 = Q 1 1 z := by
    have h1' := h2 1
    linarith
  have hstep2 : Q 1 y z = Q 1 1 z * y := by
    rw [h2 y, ha2, hb2]
    ring
  obtain ⟨a3, b3, h3⟩ := haff3 1 1
  have hb3 : b3 = 0 := by
    have h0 := h3 0
    rw [hzero 1 1 0 (Or.inr (Or.inr rfl))] at h0
    linarith
  have ha3 : a3 = Q 1 1 1 := by
    have h1' := h3 1
    linarith
  have hstep3 : Q 1 1 z = Q 1 1 1 * z := by
    rw [h3 z, ha3, hb3]
    ring
  rw [hstep1, hstep2, hstep3, hnorm]
  ring

-- ============================================================================
-- § 5. 第 5 章定理 5.5(2) 补证：三次临界根 p₃ 存在唯一、精界 (0.6823, 0.6824) 与阈值刻画
-- ============================================================================

/-- 定理 V7.2-5（第 5 章失败自信息量三次临界根的存在唯一性与精界）：
    方程 p³ + p - 1 = 0 在 ℝ 上存在唯一实根 p₃，严格满足 0.6823 < p₃ < 0.6824；
    且对任意 p ∈ (0, 1)，单次失败自信息量超越 3 次成功之和当且仅当 p₃ < p。 -/
theorem cubic_failure_root_unique_and_bounds :
    ∃! p3 : ℝ, p3 ^ 3 + p3 - 1 = 0 ∧
      (6823 / 10000 : ℝ) < p3 ∧ p3 < (6824 / 10000 : ℝ) ∧
      ∀ p : ℝ, 0 < p → p < 1 → (selfInfo (1 - p) > 3 * selfInfo p ↔ p3 < p) := by
  let h : ℝ → ℝ := fun p => p ^ 3 + p - 1
  have hmono : StrictMono h := by
    intro a b hab
    dsimp only [h]
    have hcub : a ^ 3 < b ^ 3 := by
      have hba : 0 < b - a := sub_pos.mpr hab
      have hquad : 0 < b ^ 2 + b * a + a ^ 2 := by
        have h1 : 0 ≤ (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 := by positivity
        by_contra hle
        push_neg at hle
        have hsq : (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 = 0 := by linarith
        have ha0 : a = 0 := by nlinarith
        have hb0 : b = 0 := by nlinarith
        linarith
      nlinarith
    linarith
  have hcont : ContinuousOn h (Set.Icc (6823 / 10000 : ℝ) (6824 / 10000 : ℝ)) := by
    fun_prop
  have hlo : h (6823 / 10000 : ℝ) < 0 := by dsimp only [h]; norm_num
  have hhi : 0 < h (6824 / 10000 : ℝ) := by dsimp only [h]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (h (6823 / 10000 : ℝ)) (h (6824 / 10000 : ℝ)) :=
    ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨p3, hp3_mem, hp3_eq⟩ :=
    intermediate_value_Icc (by norm_num : (6823 / 10000 : ℝ) ≤ (6824 / 10000 : ℝ)) hcont hmem
  have hp3_gt : (6823 / 10000 : ℝ) < p3 := by
    rcases eq_or_lt_of_le hp3_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hp3_lt : p3 < (6824 / 10000 : ℝ) := by
    rcases eq_or_lt_of_le hp3_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨p3, ⟨hp3_eq, hp3_gt, hp3_lt, ?_⟩, ?_⟩
  · intro p hp0 hp1
    have hiff := failure_self_information_exact_threshold.2.1 p hp0 hp1
    rw [hiff]
    constructor
    · intro hlt
      have hpos : h p3 < h p := by dsimp only [h] at hp3_eq ⊢; linarith
      exact hmono.lt_iff_lt.mp hpos
    · intro hp3p
      have hpos : h p3 < h p := hmono hp3p
      dsimp only [h] at hp3_eq hpos
      linarith
  · intro q ⟨hq_eq, _⟩
    exact hmono.injective (hq_eq.trans hp3_eq.symm)

end ProbabilityCloudStrict.V72
