# FormalZym 形式化证明完善路线图与待证义务清单（Proof Roadmap & Open Obligations）

本文档定义 `LiangGerui/FormalZym` 独立仓库在剥离自 `GLZymForge v6.5.0` 形式化验证栈基线之上，面向多智能体（`Lead + A/B`）全自动迭代验证与定理证明完善的六项核心形式化目标（`FP-01` 至 `FP-06`）。

## 1. 基线状态与核心升级方向

当前仓库已具备：
- 零外部依赖的 `Lean 4.12.0` 核心库 `verification/lean/FormalBio.lean`（有界域态射范畴、四元组 DNA 末端化学代数、单/双功能四步 BER 正反向可判定定理、通分整数共形级联节点谓词）；
- 防御纵深的 `verification/lean_bio_kernel.py`（原始字符串/插值/`«...»`/宏/`IO` 静态净化、作用域精确 `theorem` 提取、128-bit 密码学 EOF 哨兵、`#print axioms` 公理白名单审计及四类动态证明义务生成器）；
- `verification/categorical_diagrams.py`、`verification/connection_screen_z3.py`、`verification/supervisor_revisit.py`、`verification/physics_certificate.py`、`verification/bio_fault_benchmark.py` 以及 `core/enzymology.py`、`core/biophysics.py`。

在此基线上，需要系统性验证现有形式化理论并完成从**“具体常量实例检验 / 浮点转有理数桥接”**到**“全称量化演绎定理 + 严格向外有理区间紧致桥接”**的升级：

| 编号 | 形式化完善方向 | 目标模块 | 验收标准（机器可核验） |
| :---: | :--- | :--- | :--- |
| **FP-01** | 共形级联稳态通量与毒性中间体单调性全称演绎定理 | `FormalBio.lean`, `lean_bio_kernel.py`, `categorical_diagrams.py` | 在 `FormalBio.lean` 中对任意满足包络不等式 $0 < V_{\max,k}^{\text{lo}} \le V_{\max,k} \le V_{\max,k}^{\text{hi}} < V_{\max,k+1}^{\text{lo}} \le V_{\max,k+1}$ 与 $0 < K_{M,k+1} \le K_{M,k+1}^{\text{hi}}$ 的有理数（交叉相乘整数表示）及任意步数 $m$ 的级联列表，全称证明稳态通量正下界、分式函数 $\frac{K_M J}{V_{\max} - J}$ 的精确单调上界不等式 $[I_k]^* \le \frac{K_{M,k+1}^{\text{hi}} V_{\max,k}^{\text{hi}}}{V_{\max,k+1}^{\text{lo}} - V_{\max,k}^{\text{hi}}} \le I_{\text{crit},k}$ 以及联合布尔不等式覆盖率下界，替代仅对 Python 预代入常量做 `omega` 检验 |
| **FP-02** | 九大 DNA 酶家族完整末端化学代数与范畴嵌入定理 | `FormalBio.lean`, `core/enzymology.py`, `categorical_diagrams.py`, `physics_certificate.py` | 将 `FormalBio.lean` 从单/双功能 `pua_3p` BER 扩展至覆盖 `FAMILY_FORMAL_END_CHEMISTRY_SPECS` 全部 9 大酶家族反应契约（含 $\beta,\delta$-消除 `po4_3p -> PNKP -> oh_3p` 分支、$5'$-OH 激酶磷酸化、连接酶 `adenylated_5p` 中间态及非法跨家族拼接反例），并机器证明结构元定理：`composable steps ↔ ∃ out, executeChain steps head.input = some out`、级联拼接函子性 `executeChain (xs ++ ys)`、`totalDeltaGCenti (xs ++ ys)` 可加性及向 `BoundedBioMorphism` 的忠实嵌入 |
| **FP-03** | 浮点几何/超越函数到精确有理数与 Lean 整数义务的保真向外舍入桥 | `lean_bio_kernel.py`, `connection_screen_z3.py`, `supervisor_revisit.py` | 消除 Python 层将浮点近似值直接当成精确有理数送入 Lean/Z3 的精度缺口（如 `prove_dna_end_chemistry_chain_in_lean` 中 `round(float(dg_q)*100)` 与 `min(-1, ...)` 钳位、`SE(3)` 螺旋三角函数与欧氏范数开方、WLC 自由能浮点求值）：对 WLC 有理函数 $\frac{x^2(3-2x)}{4(1-x)}$、距离平方 $d^2$、中心轴横向弦距离平方 $r_{\perp,\min}^2$ 及 $\cos/\sin$ 采用精确有理算术或经证明的向外有理区间上下界，确保 Lean 证明的离散不等式严格蕴含连续物理不等式 |
| **FP-04** | `3D SE(3)+WLC 兼容 => 1D 区间外包络兼容` 松弛定理与 Z3 非空前提检验 | `FormalBio.lean`, `connection_screen_z3.py`, `categorical_diagrams.py` | 形式化检验并机器证明三维螺旋拉回可行集向一维有理三角不等式外包络投影的包含关系（或定位任何参数边界反例并从第一性原理对齐模型）；对所有 Z3 全称蕴含反证查询强制增加前提可满足性（non-vacuity `sat` witness）与 `unknown`/超时失败闭合检验，确保与 `Fraction` 路径严格等价 |
| **FP-05** | 有限样本分裂共形分位秩与向外端点包含定理 | `FormalBio.lean`, `supervisor_revisit.py` | 在 `FormalBio.lean` 中机器证明有限样本分位秩整数等价条件 $\lceil (n + 1)(1 - \alpha) \rceil \le n \iff n \ge \lceil (1 - \alpha)/\alpha \rceil$ 及向外舍入区间 $[L', U'] \supseteq [L, U]$ 的覆盖率单调保持定理，并与 `ConditionAwareConformalKinetics` 边界测试逐一对齐 |
| **FP-06** | 内核安全加固、真实 `Lean 4.12.0 + Z3 5.5.0` 全覆盖测试与打包独立性 | `lean_bio_kernel.py`, `scripts/install_lean4_12_0.sh`, `tests/`, `pyproject.toml` | 在安装真实 `Lean 4.12.0` 与 `Z3 5.5.0` 的环境中运行全量正向证明、反例证伪、词法/作用域/宏逃逸对抗测试、72 用例生物故障基准与仓库外 `pip install` wheel 独立导入核验，确保零 `sorryAx`、零死代码、零静默降级 |
