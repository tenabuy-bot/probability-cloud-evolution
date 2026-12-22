# Theory of Probability Cloud Evolution — Final Archival Release (`v1.0.0`)
### 《概率云演化论：广义演化动力学》学术定版归档库（GitHub · Zenodo · ORCID · Lean 4）

[![Lean 4 CI](https://github.com/tenabuy-bot/probability-cloud-evolution/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/tenabuy-bot/probability-cloud-evolution/actions/workflows/lean_ci.yml)
[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24454845.svg)](https://doi.org/10.5281/zenodo.24454845)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0003--1484--4984-A6CE39?logo=orcid)](https://orcid.org/0009-0003-1484-4984)
[![Lean 4 Verified](https://img.shields.io/badge/Lean_4.14.0-80%2F80_Theorems_%7C_0_sorry_%7C_0_custom_axioms-1B365D)](audit/lean4_axiom_audit_80_theorems.log)
[![License](https://img.shields.io/badge/License-CC--BY--4.0_%2F_MIT-0F766E)](LICENSE)

**Author / 作者**：Wei Xiong (熊巍) · Independent Researcher  
**Series / 系列定位**：Book II of the Xiong Wei Trilogy (*Generalized Evolutionary Dynamics / Becoming*)  
**Archival Version / 定版标识**：`v1.0.0`（对齐全书 V8.0 公理化体系 ＋ V9.0 闭环形式化 80 定理 · 2026-12-21）

---

## 1. Overview / 核心内容总览

This repository archives the **final citable academic release (`v1.0.0`)** of *Theory of Probability Cloud Evolution: Generalized Evolutionary Dynamics*, unifying:

1. **The Stratified "3+2" Axiomatic Architecture (主客观解耦的“3+2”分层公理体系)**  
   - **Layer 0 (Objective Cosmic Meta-Axioms · 100% Strictly Independent)**:
     - **M1 (*The World is Probabilistic*)**: Underlying state evolution on probability/density manifolds with irreversible coarse-grained classic record locking and global total-entropy non-decrease ($\Delta S_{\mathrm{tot}} \ge 0$).
     - **M2 (*Stability is an Attractor*)**: Metastable attractor basins $\mathcal{B}(A_k)$ separated by strictly positive saddle barriers $\Delta V > 0$, directly yielding the **Barrier Dichotomy (`R1`)** and **Closed-System Freezing Law (`R7`)**.
     - **M3 (*Perturbation is Resonance*)**: Non-isolated subsystem coupling quantified by mutual information $I(A;B) \ge 0$ and forced damped Lorentzian spectral response $R(\omega)$, yielding **Resonance Barrier Breaking (`R2`)**.
   - **Structural Bridge (4-Stage Agent Birth Phase Gate)**: Formal non-equilibrium structural ladder from physical entities (Stage 0) $\to$ autopoietic proto-life (Stage 1) $\to$ first-order intelligent agents ($K=1$, Stage 2) $\to$ second-order reflective free agents & multi-agent civilizations ($K \ge 2$, Stage 3).
   - **Layer 1 (Conditionally Derived Agential Laws — Zero Extra Axioms)**:
     - **P1 (*Selection is Collapse*)**: Bayesian projective belief contraction (idempotent, strictly irreversible, total-variance non-increasing, Schur-complement Loewner contraction) plus active $O(\delta^2)$ saddle-leveraged causal intervention.
     - **P2 (*Intelligence is Chain Volume & Entropy Control*)**: Two-dimensional Pareto partial order $\mathbf{I} = (L\ln b,\ -\ln P(A))$ separating intelligent branching foresight from passive physical domino cascades (`R3–R6, R8`).

2. **Epistemic Hygiene & Four-Level Passport (`Layer A / B-Phys / B / C`)**  
   Every theorem, empirical model, physical interface constant (Book I v2.0 `MIC-1..4` falsification firewall), and philosophical orientation claim is strictly quarantined by explicit epistemic tags—accompanied by **three preregistered out-of-sample falsification protocols (Lock 4)**.

3. **Machine-Checked Lean 4 Formalization (`80 / 80` Theorems · `0 sorry` · `0` Custom Axioms)**  
   Every mathematical core proposition and audit counterexample in the paper is independently compiled and verified by the **Lean 4 (`v4.14.0`) + Mathlib4** kernel.

---

## 2. Repository Layout / 归档目录结构

```text
.
├── README.md                                          # Bilingual archival homepage (this file)
├── CITATION.cff                                       # GitHub / Zenodo / ORCID citation metadata
├── .zenodo.json                                       # Zenodo archival deposit schema
├── LICENSE                                            # Dual license: CC-BY-4.0 (papers) + MIT (Lean 4)
├── UPLOAD_CHECKLIST_GitHub_Zenodo_ORCID.md            # Final 4-step upload & DOI/ORCID binding guide
├── .github/workflows/lean_ci.yml                      # Automated Lean 4 CI (builds & audits all 80 theorems)
├── paper/
│   ├── Theory_of_Probability_Cloud_Evolution_v1.0_EN.tex   # International English preprint (LaTeX source)
│   ├── Theory_of_Probability_Cloud_Evolution_v1.0_EN.pdf   # Compiled English academic preprint (PDF)
│   ├── 概率云演化论_学术预印本定版_v1.0_ZH.md               # Formal Chinese academic preprint (Markdown)
│   ├── 概率云演化论_学术预印本定版_v1.0_ZH.pdf              # Compiled Chinese academic preprint (PDF)
│   ├── 概率云演化论_学术预印本定版_v1.0_ZH.docx             # Formal Chinese academic preprint (Word)
│   └── supplement/
│       ├── 概率云演化论_V8.0_严格公理化出版定稿.md          # Complete V8.0 formal monograph (supplement)
│       └── 概率云演化论_全定理与全推论通俗白话导读.md        # Plain-Chinese guide to all axioms, R1–R8 & 80 theorems
├── lean/ProbabilityCloudStrict/                       # Portable Lean 4 v4.14.0 verification package
│   ├── lean-toolchain
│   ├── lakefile.toml                                  # Official mathlib4 v4.14.0 git dependency (CI-ready)
│   ├── ProbabilityCloudStrict.lean
│   └── ProbabilityCloudStrict/                        # 9 theorem modules + AxiomAudit.lean (80/80)
└── audit/
    ├── lean4_axiom_audit_80_theorems.log              # Verbatim Lean 4 `#print axioms` output (80/80)
    ├── theorem_to_lean4_map.csv                       # Machine-readable 80-theorem index
    └── SHA256SUMS.txt                                 # Cryptographic SHA-256 archival checksums
```

---

## 3. Lean 4 Verification Matrix (`80 / 80` Declarations)

| Module (`ProbabilityCloudStrict.*`) | Theorems | Scope & Key Verified Results |
|---|---:|---|
| `Ch1_Foundations` | 16 | Shannon entropy, Gibbs inequality, Lyapunov horizon, effective boundary, idempotent/irreversible Bayesian collapse, law of total variance, $n$-dim Schur complement, discrete Fokker–Planck H-theorem, OU analytical dynamics |
| `Ch2_ChainAndSynergy` | 10 | Chain error recursion & scaling, process verification, total correlation = KL divergence, subadditivity, tight $M$-agent synergy bound $1 - 1/M$, continuous Gaussian negative differential entropy counterexample, undiluted pairwise resonance |
| `Ch3_EmergenceAndCausality` | 14 | T1 soft modus ponens / Fano bound / damped liar convergence; T2 `ConfoundedSCM` & `doIntervene`, backdoor adjustment, rooster spurious correlation, Simpson's paradox strict reversal, observational non-identifiability, propagation decay; T3 Koopman duality & invariant occupation; T4 metacognitive calibration ($0<\alpha<2$); reason–emotion double-well ($\Delta U = 7/192$) |
| `Ch4_ComputabilityAndEvolution` | 3 | Eigen error catastrophe threshold ($\sigma q^L > 1$), Cantor diagonalization (`[propext]` only), abstract halting undecidability (`[propext]` only) |
| `Ch5_ConvergenceAndAntifragility` | 9 | Jensen multiplicative distortion, quadratic Taylor remainder & true $O(\sigma^2)$ convergence, 4-factor non-uniqueness audit, open dissipative non-conservation & Landauer ledger, exact failure-value threshold, uniform pruning drop, Kramers zero-noise freeze, interior optimal exploration $\varepsilon^* = \beta/(\alpha+\beta)$ |
| `RevisedAxioms` | 11 | Barrier dichotomy (`R1`), Lorentzian resonance peak & critical threshold breaking (`R2`), domino cascade extinction vs. sustained (`R3`), Markov DPI (`R4`), intelligence separation (`R5`), saddle $O(\delta^2)$ leverage (`R6`), closed-system freezing (`R7`), effective chain volume & asymmetric control cost (`R8`) |
| `V72_AuditLemmas` | 5 | Tight diagonal attainment of $1-1/M$, 2D Pareto non-totality of intelligence, non-uniform pruning entropy-increase counterexample, multilinear zero-veto uniqueness, exact cubic failure root uniqueness & bounds ($p_3 \in (0.682, 0.683)$) |
| `V80_ThreePlusTwoAxioms` | 5 | `M1–M3` consistency & 3/3 strict pairwise independence, agentless cosmic model existence, `AgentGate ⇒ P1`, `AgentGate ⇒ P2`, $K \ge 2$ free-agent softmax directional reweighting ($\pi_\gamma(a^*) > p(a^*)$) |
| `V90_ClosureTheorems` | 7 | **Theorem 5.2-B** finite-time discrete Grönwall $O(\sigma^2)$ bound & uniform vanishing limit, **T5** collective bistable synergy phase threshold, **Theorem 3.2-B** truth-degree window invariance & monotonicity, **MIC-1..4** falsification firewall insulation (0 axioms — pure constructive!), $k$-step Landauer cumulative erasure lower bound, Bhattacharyya overlap bounds ($0 \le BC \le 1$) |
| **Total Verified** | **80** | **0 `sorryAx` · 0 custom `axiom` · 1 constructive (0 ax) · 2 `[propext]` · 77 `[propext, Classical.choice, Quot.sound]`** |

---

## 4. Reproducing the Lean 4 Proofs Locally / 本地复现指南

```bash
cd lean/ProbabilityCloudStrict
lake exe cache get
lake build ProbabilityCloudStrict
lake env lean ProbabilityCloudStrict/AxiomAudit.lean
```

---

## 5. How to Cite / 学术引用格式

```bibtex
@misc{xiong2026probabilitycloud,
  author       = {Xiong, Wei},
  title        = {{Theory of Probability Cloud Evolution: A Stratified 3+2 Axiomatic
                   Framework for Non-Equilibrium Dynamics, Agential Emergence, and
                   Mechanically Verified Convergence}},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24454845},
  url          = {https://doi.org/10.5281/zenodo.24454845}
}
```
