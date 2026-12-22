import ProbabilityCloudStrict.Ch1_Foundations

/-!
# Chapter 2: 概率链长、真·信息论协同度 η、紧上界纠错与不稀释共振度

本模块严格证明《概率云演化论》第 2 章的全部核心定理，彻底废除旧版 Lean 工程中“把熵次可加性当输入假设”的假证明：
1. 2.3.1–2.3.2 概率链误差递推闭式上界、最大可靠链长 L_max 对数标度律与过程校验坍缩防发散定理；
2. 2.4.2 **真·文明协同度 η = 1 - H(P_group) / ∑ H(P_i) 信息论证明**（对一般 M 主体有限乘积空间！）：
   - 从零定义联合分布、第 i 个边缘分布与乘积独立分布；
   - 从零证明恒等式 `∑ H(P_i) - H(P_group) = D_KL(P_group ‖ ∏ P_i)`；
   - 由第 1 章吉布斯不等式推出次可加性 `H(P_group) ≤ ∑ H(P_i)`（零假设！）；
   - 证明 `η ∈ [0, 1]` 且 `η = 0 ↔ 全体主体严格相互独立`；
3. **科学审计重要发现（紧上界纠错定理）**：
   - 证明任意离散联合分布恒满足 `H(P_group) ≥ H(P_j)`（单调性），故 `η ≤ 1 - H(P_j) / ∑ H(P_i)`；
   - 特别地，对于 M 个等熵主体，η 的真实数学上界是 `1 - 1/M` 而非 `1`（例如 M=2 时 η 永不超过 1/2）；
4. **科学审计反例**：证明原始连续高斯微分熵在 σ² < (2πe)⁻¹ 时严格为负，形式化确认 η 必须使用离散香农熵或非负基准；
5. 2.4.3 不稀释配对均值群体共振度 H_civ 的规模尺度不变性，对比 M 阶连乘指数塌缩。
-/

namespace ProbabilityCloudStrict.Ch2

open BigOperators Finset Filter Topology ProbabilityCloudStrict.Ch1

-- ============================================================================
-- § 1. 概率链误差递推上界与最大可靠链长 L_max（2.3.1–2.3.2 · #g201–#g203）
-- ============================================================================

/-- 定理 2.1(a)（概率链误差等比发散闭式上界）：
    若每步推演误差满足 e_{k+1} ≤ r · e_k + ε（r > 1, ε ≥ 0），则第 n 步误差严格受控于
    e_n ≤ r^n e_0 + ε (r^n - 1)/(r - 1)。 -/
theorem probability_chain_error_bound
    (e : ℕ → ℝ) (r eps : ℝ) (hr : 1 < r)
    (hstep : ∀ k, e (k + 1) ≤ r * e k + eps) :
    ∀ n : ℕ, e n ≤ r ^ n * e 0 + eps * ((r ^ n - 1) / (r - 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hr_pos : 0 < r := by linarith
    have hr1 : r - 1 ≠ 0 := by linarith
    calc e (k + 1)
        ≤ r * e k + eps := hstep k
      _ ≤ r * (r ^ k * e 0 + eps * ((r ^ k - 1) / (r - 1))) + eps := by
          linarith [mul_le_mul_of_nonneg_left ih (le_of_lt hr_pos)]
      _ = r ^ (k + 1) * e 0 + eps * ((r ^ (k + 1) - 1) / (r - 1)) := by
          rw [pow_succ']
          field_simp [hr1]
          ring

/-- 定理 2.1(b)（最大可靠链长 L_max 精确对数标度律）：
    设 r = exp(λ Δt)（λ > 0, Δt > 0）、初值误差 e₀ = 0、单步误差 ε > 0、容忍阈值 ε_tol > 0，
    则误差上界不超过 ε_tol 当且仅当链长 n 不超过 (1/(λΔt)) ln(1 + ε_tol (e^{λΔt} - 1) / ε)。 -/
theorem max_reliable_chain_length_scaling
    (lam dt eps eps_tol : ℝ) (n : ℕ)
    (hlam : 0 < lam) (hdt : 0 < dt) (heps : 0 < eps) (htol : 0 < eps_tol) :
    let r := Real.exp (lam * dt)
    eps * ((r ^ n - 1) / (r - 1)) ≤ eps_tol ↔
      (n : ℝ) ≤ (1 / (lam * dt)) * Real.log (1 + eps_tol * (r - 1) / eps) := by
  dsimp only
  have hlt_pos : 0 < lam * dt := mul_pos hlam hdt
  have hr_gt1 : 1 < Real.exp (lam * dt) := Real.one_lt_exp_iff.mpr hlt_pos
  have hr_sub_pos : 0 < Real.exp (lam * dt) - 1 := sub_pos.mpr hr_gt1
  have harg_pos : 0 < 1 + eps_tol * (Real.exp (lam * dt) - 1) / eps := by positivity
  have hpow : (Real.exp (lam * dt)) ^ n = Real.exp ((n : ℝ) * (lam * dt)) := by
    rw [← Real.exp_nat_mul]
  rw [hpow]
  constructor
  · intro h
    have h1 : Real.exp ((n : ℝ) * (lam * dt)) ≤ 1 + eps_tol * (Real.exp (lam * dt) - 1) / eps := by
      have hdiv : (Real.exp ((n : ℝ) * (lam * dt)) - 1) / (Real.exp (lam * dt) - 1) ≤ eps_tol / eps := by
        rw [le_div_iff₀ heps]
        linarith
      have hmul := (div_le_iff₀ hr_sub_pos).mp hdiv
      have : eps_tol / eps * (Real.exp (lam * dt) - 1) = eps_tol * (Real.exp (lam * dt) - 1) / eps := by
        ring
      linarith
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at hlog
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlt_pos]
    exact hlog
  · intro h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlt_pos] at h
    have hexp := Real.exp_le_exp.mpr h
    rw [Real.exp_log harg_pos] at hexp
    have hsub : Real.exp ((n : ℝ) * (lam * dt)) - 1 ≤ eps_tol * (Real.exp (lam * dt) - 1) / eps := by
      linarith
    have hdiv : (Real.exp ((n : ℝ) * (lam * dt)) - 1) / (Real.exp (lam * dt) - 1) ≤ eps_tol / eps := by
      rw [div_le_iff₀ hr_sub_pos]
      have : eps_tol / eps * (Real.exp (lam * dt) - 1) = eps_tol * (Real.exp (lam * dt) - 1) / eps := by
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt heps)
    have hcancel : eps * (eps_tol / eps) = eps_tol := mul_div_cancel₀ _ (ne_of_gt heps)
    linarith

/-- 定理 2.1(c)（周期性过程校验坍缩防指数发散定理）：
    若每隔 m ≥ 1 步施加一次现实校验坍缩（将周期起点的累积误差重置回不超过 e_reset ≥ 0），
    而周期内每步误差按 e_{k+1} ≤ r · e_k + ε 增长（r > 1, ε ≥ 0），
    则对任意长程步数 n ∈ ℕ，误差全局一致受限于常上界 r^m e_reset + ε (r^m - 1)/(r - 1)，
    彻底打破无校验时的指数发散。 -/
theorem process_verification_prevents_blowup
    (e : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (r eps e_reset : ℝ)
    (hr : 1 < r) (heps : 0 ≤ eps) (hres_nn : 0 ≤ e_reset)
    (hstep : ∀ k, (k + 1) % m ≠ 0 → e (k + 1) ≤ r * e k + eps)
    (hreset : ∀ q : ℕ, e (q * m) ≤ e_reset) :
    ∀ n : ℕ, e n ≤ r ^ m * e_reset + eps * ((r ^ m - 1) / (r - 1)) := by
  intro n
  set q := n / m
  set rem := n % m
  have hrem_lt : rem < m := Nat.mod_lt n hm
  have hn_eq : n = q * m + rem := by
    simp only [q, rem]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod n m).symm
  -- 在当前周期 [q*m, q*m + rem] 内做局部归纳
  have hlocal : ∀ j : ℕ, j < m →
      e (q * m + j) ≤ r ^ j * e (q * m) + eps * ((r ^ j - 1) / (r - 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hkm
      have hk_lt : k < m := Nat.lt_of_succ_lt hkm
      have hih := ih hk_lt
      have hmod_ne : (q * m + k + 1) % m ≠ 0 := by
        have h1 : q * m + k + 1 = q * m + (k + 1) := by omega
        rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hkm]
        omega
      have hst := hstep (q * m + k) hmod_ne
      have hr_pos : 0 < r := by linarith
      have hr1 : r - 1 ≠ 0 := by linarith
      calc e (q * m + (k + 1))
          = e (q * m + k + 1) := by ring_nf
        _ ≤ r * e (q * m + k) + eps := hst
        _ ≤ r * (r ^ k * e (q * m) + eps * ((r ^ k - 1) / (r - 1))) + eps := by
            linarith [mul_le_mul_of_nonneg_left hih (le_of_lt hr_pos)]
        _ = r ^ (k + 1) * e (q * m) + eps * ((r ^ (k + 1) - 1) / (r - 1)) := by
            rw [pow_succ']
            field_simp [hr1]
            ring
  have h1 := hlocal rem hrem_lt
  have hpow_le : r ^ rem ≤ r ^ m := pow_le_pow_right₀ (le_of_lt hr) (le_of_lt hrem_lt)
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hfrac_le : (r ^ rem - 1) / (r - 1) ≤ (r ^ m - 1) / (r - 1) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hr1_pos)
  have hreset_q := hreset q
  have hterm1 : r ^ rem * e (q * m) ≤ r ^ m * e_reset := by
    have hpow_nn : 0 ≤ r ^ rem := pow_nonneg (by linarith) rem
    calc r ^ rem * e (q * m) ≤ r ^ rem * e_reset := mul_le_mul_of_nonneg_left hreset_q hpow_nn
      _ ≤ r ^ m * e_reset := mul_le_mul_of_nonneg_right hpow_le hres_nn
  have hterm2 : eps * ((r ^ rem - 1) / (r - 1)) ≤ eps * ((r ^ m - 1) / (r - 1)) :=
    mul_le_mul_of_nonneg_left hfrac_le heps
  rw [hn_eq]
  linarith

-- ============================================================================
-- § 2. 多主体群体概率云与真·信息论文明协同度 η（2.4.1–2.4.2 · #g205–#g206）
-- ============================================================================

section MultiAgentSynergy

variable {M : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

/-- 多主体联合概率分布的第 i 个边缘分布 P_i(s) = ∑_{x : x i = s} P_group(x) -/
def agentMarginal (P : FinDist (Fin M → S)) (i : Fin M) : FinDist S where
  prob := fun s => ∑ x ∈ Finset.univ.filter (fun x : Fin M → S => x i = s), P.prob x
  nonneg := fun s => Finset.sum_nonneg (fun x _ => P.nonneg x)
  sum_one := by
    dsimp only
    rw [Finset.sum_fiberwise_of_maps_to (g := fun x : Fin M → S => x i)
        (fun _ _ => Finset.mem_univ _)]
    exact P.sum_one

/-- 多主体边缘直积分布（完全独立基准）P_indep(x) = ∏_{i} P_i(x i) -/
def indepProduct (P : FinDist (Fin M → S)) : FinDist (Fin M → S) where
  prob := fun x => ∏ i : Fin M, (agentMarginal P i).prob (x i)
  nonneg := fun x => Finset.prod_nonneg (fun i _ => (agentMarginal P i).nonneg (x i))
  sum_one := by
    rw [← Fintype.prod_sum (fun (i : Fin M) (s : S) => (agentMarginal P i).prob s)]
    apply Finset.prod_eq_one
    intro i _
    exact (agentMarginal P i).sum_one

/-- 若联合概率 P(x) > 0，则每个边缘概率 P_i(x i) > 0 -/
lemma marginal_pos_of_joint_pos (P : FinDist (Fin M → S)) {x : Fin M → S}
    (hx : 0 < P.prob x) (i : Fin M) : 0 < (agentMarginal P i).prob (x i) := by
  have hle : P.prob x ≤ (agentMarginal P i).prob (x i) := by
    apply Finset.single_le_sum (fun y _ => P.nonneg y)
    simp
  linarith

/-- 若联合概率 P(x) > 0，则独立直积分布 P_indep(x) > 0（满足吉布斯不等式绝对连续条件） -/
lemma indepProduct_pos_of_joint_pos (P : FinDist (Fin M → S)) {x : Fin M → S}
    (hx : 0 < P.prob x) : 0 < (indepProduct P).prob x := by
  unfold indepProduct; dsimp only
  apply Finset.prod_pos
  intro i _
  exact marginal_pos_of_joint_pos P hx i

/-- 关键边缘求和恒等式：∑_x P(x) log P_i(x i) = ∑_s P_i(s) log P_i(s) -/
lemma sum_joint_log_marginal (P : FinDist (Fin M → S)) (i : Fin M) :
    ∑ x : Fin M → S, P.prob x * Real.log ((agentMarginal P i).prob (x i)) =
    ∑ s : S, (agentMarginal P i).prob s * Real.log ((agentMarginal P i).prob s) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin M → S => x i)
      (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro s _
  have hcong : ∀ x ∈ Finset.univ.filter (fun x : Fin M → S => x i = s),
      P.prob x * Real.log ((agentMarginal P i).prob (x i)) =
      P.prob x * Real.log ((agentMarginal P i).prob s) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  rw [Finset.sum_congr rfl hcong, ← Finset.sum_mul]
  rfl

/-- 定理 2.2(a)（总相关性 / 互信息恒等式）：
    ∑_{i=1}^M H(P_i) - H(P_group) = D_KL(P_group ‖ ∏_{i=1}^M P_i)（零假设从香农熵定义严证！） -/
theorem total_correlation_eq_klDiv (P : FinDist (Fin M → S)) :
    (∑ i : Fin M, (agentMarginal P i).shannonEntropy) - P.shannonEntropy =
    FinDist.klDiv P (indepProduct P) := by
  unfold FinDist.shannonEntropy FinDist.klDiv
  have hkl : ∑ x : Fin M → S, P.prob x * Real.log (P.prob x / (indepProduct P).prob x) =
      ∑ x : Fin M → S, P.prob x * Real.log (P.prob x) -
      ∑ x : Fin M → S, ∑ i : Fin M, P.prob x * Real.log ((agentMarginal P i).prob (x i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P.prob x = 0
    · simp [hx]
    · have hx_pos : 0 < P.prob x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)
      have hprod_pos : 0 < (indepProduct P).prob x := indepProduct_pos_of_joint_pos P hx_pos
      rw [Real.log_div hx (ne_of_gt hprod_pos)]
      have hlog_prod : Real.log ((indepProduct P).prob x) =
          ∑ i : Fin M, Real.log ((agentMarginal P i).prob (x i)) := by
        unfold indepProduct; dsimp only
        apply Real.log_prod
        intro i _
        exact ne_of_gt (marginal_pos_of_joint_pos P hx_pos i)
      rw [hlog_prod, mul_sub, Finset.mul_sum]
  rw [hkl, Finset.sum_comm]
  simp_rw [sum_joint_log_marginal, Finset.sum_neg_distrib]
  ring

/-- 定理 2.2(b)（香农熵次可加性定理 — 绝不作为输入假设，由吉布斯不等式真推出！） -/
theorem shannon_entropy_subadditive (P : FinDist (Fin M → S)) :
    P.shannonEntropy ≤ ∑ i : Fin M, (agentMarginal P i).shannonEntropy := by
  have h1 := total_correlation_eq_klDiv P
  have h2 : 0 ≤ FinDist.klDiv P (indepProduct P) :=
    FinDist.gibbs_inequality P (indepProduct P) (fun _ hx => indepProduct_pos_of_joint_pos P hx)
  linarith

/-- 定理 2.2(c)（离散香农熵单调性）：联合熵不小于任意单个主体的边缘熵 H(P_i) ≤ H(P_group) -/
theorem joint_entropy_ge_marginal (P : FinDist (Fin M → S)) (i : Fin M) :
    (agentMarginal P i).shannonEntropy ≤ P.shannonEntropy := by
  unfold FinDist.shannonEntropy
  rw [neg_le_neg_iff, ← sum_joint_log_marginal P i]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : P.prob x = 0
  · simp [hx]
  · have hx_pos : 0 < P.prob x := lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)
    have hle : P.prob x ≤ (agentMarginal P i).prob (x i) := by
      apply Finset.single_le_sum (fun y _ => P.nonneg y); simp
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hle) (le_of_lt hx_pos)

/-- 文明协同度 η = 1 - H(P_group) / ∑_{i=1}^M H(P_i) 的第一性定义 -/
noncomputable def synergyEta (P : FinDist (Fin M → S)) : ℝ :=
  1 - P.shannonEntropy / (∑ i : Fin M, (agentMarginal P i).shannonEntropy)

/-- 定理 2.2(d)（文明协同度 η 完整定理 + 紧上界科学纠错）：
    当个体总熵 ∑ H(P_i) > 0 时，从香农熵定义出发严格证明：
    (1) 0 ≤ η ≤ 1；
    (2) η = 0 ↔ 群体完全相互独立（P = ∏ P_i）；
    (3) **紧上界纠错**：对任意成员 j，恒有 η ≤ 1 - H(P_j) / ∑ H(P_i)！
        特别地，若 M 个主体等熵（H(P_i) = h > 0），则 η ≤ 1 - 1/M（绝不可能对有限 M 达到 1）。 -/
theorem normalized_synergy_eta_rigorous (P : FinDist (Fin M → S))
    (h_sum_pos : 0 < ∑ i : Fin M, (agentMarginal P i).shannonEntropy) :
    0 ≤ synergyEta P ∧
    synergyEta P ≤ 1 ∧
    (synergyEta P = 0 ↔ P = indepProduct P) ∧
    (∀ j : Fin M, synergyEta P ≤ 1 - (agentMarginal P j).shannonEntropy /
      (∑ i : Fin M, (agentMarginal P i).shannonEntropy)) := by
  set Hsum := ∑ i : Fin M, (agentMarginal P i).shannonEntropy
  have hsub : P.shannonEntropy ≤ Hsum := shannon_entropy_subadditive P
  have hnn : 0 ≤ P.shannonEntropy := P.shannonEntropy_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 0 ≤ η
    unfold synergyEta
    have hdiv : P.shannonEntropy / Hsum ≤ 1 := (div_le_one h_sum_pos).mpr hsub
    linarith
  · -- η ≤ 1
    unfold synergyEta
    have hdiv : 0 ≤ P.shannonEntropy / Hsum := div_nonneg hnn (le_of_lt h_sum_pos)
    linarith
  · -- η = 0 ↔ P = ∏ P_i
    unfold synergyEta
    have hiff1 : 1 - P.shannonEntropy / Hsum = 0 ↔ P.shannonEntropy = Hsum := by
      constructor
      · intro h
        have h1 : P.shannonEntropy / Hsum = 1 := by linarith
        exact (div_eq_one_iff_eq (ne_of_gt h_sum_pos)).mp h1
      · intro h
        rw [h, div_self (ne_of_gt h_sum_pos), sub_self]
    rw [hiff1]
    have hkl := total_correlation_eq_klDiv P
    have hgibbs_iff := FinDist.gibbs_eq_zero_iff P (indepProduct P)
      (fun _ hx => indepProduct_pos_of_joint_pos P hx)
    constructor
    · intro heq
      apply hgibbs_iff.mp
      linarith
    · intro hindep
      have h0 := hgibbs_iff.mpr hindep
      linarith
  · -- 紧上界 η ≤ 1 - H(P_j) / ∑ H(P_i)
    intro j
    unfold synergyEta
    have hmono : (agentMarginal P j).shannonEntropy ≤ P.shannonEntropy :=
      joint_entropy_ge_marginal P j
    have hdiv : (agentMarginal P j).shannonEntropy / Hsum ≤ P.shannonEntropy / Hsum :=
      div_le_div_of_nonneg_right hmono (le_of_lt h_sum_pos)
    linarith

/-- 推论 2.2(e)（M 个等熵主体的精确上界 1 - 1/M）：例如 M = 2 时 η 永不超过 1/2 -/
theorem equal_entropy_synergy_tight_bound (P : FinDist (Fin M → S))
    (hM : 0 < M) (h : ℝ) (hh : 0 < h)
    (heq : ∀ i : Fin M, (agentMarginal P i).shannonEntropy = h) :
    synergyEta P ≤ 1 - 1 / (M : ℝ) := by
  have hsum : ∑ i : Fin M, (agentMarginal P i).shannonEntropy = (M : ℝ) * h := by
    simp [heq, Finset.sum_const, nsmul_eq_mul]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum_pos : 0 < ∑ i : Fin M, (agentMarginal P i).shannonEntropy := by
    rw [hsum]; exact mul_pos hM_pos hh
  have hbound := (normalized_synergy_eta_rigorous P hsum_pos).2.2.2 ⟨0, hM⟩
  rw [heq ⟨0, hM⟩, hsum] at hbound
  have hdiv : h / ((M : ℝ) * h) = 1 / (M : ℝ) := by
    field_simp [ne_of_gt hM_pos, ne_of_gt hh]; ring
  linarith

end MultiAgentSynergy

/-- 科学审计反例 2.3（连续微分熵可为负，不能直接代入未归一化 η）：
    对一维高斯分布 N(0, σ²)，其连续微分熵 h = (1/2) ln(2πe σ²) 在 σ² < (2πe)⁻¹ 时严格为负！ -/
theorem continuous_gaussian_differential_entropy_negative_counterexample
    (sigma_sq : ℝ) (hpos : 0 < sigma_sq)
    (hsmall : sigma_sq < 1 / (2 * Real.pi * Real.exp 1)) :
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * sigma_sq) < 0 := by
  have h2pe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have harg_pos : 0 < 2 * Real.pi * Real.exp 1 * sigma_sq := mul_pos h2pe hpos
  have harg_lt : 2 * Real.pi * Real.exp 1 * sigma_sq < 1 := by
    have hmul := mul_lt_mul_of_pos_left hsmall h2pe
    have hc : 2 * Real.pi * Real.exp 1 * (1 / (2 * Real.pi * Real.exp 1)) = 1 := by
      field_simp [ne_of_gt h2pe]
    linarith
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * sigma_sq) < 0 :=
    Real.log_neg harg_pos harg_lt
  linarith

-- ============================================================================
-- § 3. 不稀释配对均值群体共振度 H_civ 的规模尺度不变性（2.4.3 · #g206）
-- ============================================================================

/-- 定理 2.4（配对均值 H_civ 严格规模不变 vs M 阶连乘指数下溢）：
    当任意两异主体重叠度恒为 c ∈ (0, 1) 时，配对均值 H_civ(M) 恒等于 c（与规模 M 无关），
    而 M 阶连乘 c^M 当 M → ∞ 时以指数速率衰减至 0。 -/
theorem undiluted_pairwise_resonance_scale_invariant (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (∀ M : ℕ, 2 ≤ M →
      (1 / ((M : ℝ) * ((M : ℝ) - 1))) *
        (∑ i : Fin M, ∑ _j ∈ Finset.univ.erase i, c) = c) ∧
    Tendsto (fun M : ℕ => c ^ M) atTop (nhds 0) := by
  constructor
  · intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hinner : ∀ i : Fin M, ∑ _j ∈ Finset.univ.erase i, c = ((M : ℝ) - 1) * c := by
      intro i
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M)
      rw [hcast]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hM_pos, ne_of_gt hM1_pos]; ring
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hc0) hc1

end ProbabilityCloudStrict.Ch2
