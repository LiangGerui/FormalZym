# FormalZym 形式化组合酶学专题技术规范（Formal Compositional Enzymology Specification）

> **科研完整性与执行状态边界声明**：本规范定义 `FormalZym` 的形式化组合酶学（Formal Compositional Enzymology）数学模型、定理证明义务与软件工程契约。一切执行状态报告严格服从 [`SCIENTIFIC_INTEGRITY.md`](../SCIENTIFIC_INTEGRITY.md) 的七态分类体系（`not_executed`、`simulated`、`execution_failed`、`exited_output_unparsed`、`computation_completed`、`software_integrity_passed`、`independently_scientifically_validated`）：
> 1. `lean_kernel_verified: True` **仅且唯仅**在真实 `lean`（`Lean 4.12.0`）内核进程编译目标定理返回退出码 `0`，且解析 `#print axioms` 输出确认全部传递依赖公理满足 $\mathrm{Axioms}(\mathcal{T}) \subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$（零 `sorryAx`、零自定义未证 `axiom`）时签发；当运行环境未安装 `lean` 二进制时，必须如实输出 `lean_kernel_verified: False`（对应 `execution_status: "not_executed"`），严禁以 Python `Z3` 或 `fractions.Fraction` 核验结果冒充 Lean 内核证明。
> 2. 合成故障注入基准（`bio_fault_benchmark.py`）恒保持 `execution_status: "simulated"` 与 `eligible_as_formal_evidence: False`；所有纯软件计算与形式化定理核验输出恒保持 `independently_scientifically_validated: False`。
> 3. 水解型 AP 核酸内切酶 `APE1`（`EC 3.1.25.1`）与 `Endo IV`（`EC 3.1.21.2`）统一归属 Family 1 `nucleases_dnase`；单功能 DNA 糖基化酶（如 `UDG` `EC 3.2.2.27`）与双功能 DNA 糖基化酶/AP 裂合酶（`EC 4.2.99.18`，如 `NEIL1`--`3`、`Fpg`、`Endo III`、`Endo VIII`）归属 Family 7 `dna_repair_glycosylases`。

## 2. 支柱一：DNA $5'/3'$ 末端化学与链拓扑资源代数

### 2.1 资源状态四元组与分类前缀过滤签名

传统一维拓扑标签（如仅区分 `gapped_dsDNA` 与 `nicked_dsDNA`）无法捕获核酸切口处 $5'$ 与 $3'$ 末端的阻塞性化学修饰，从而可能放行生化上无法发生聚合延伸或磷酸二酯键连接反应的错误酶组合。`v1.0.0` 在 `verification/lean/FormalBio.lean`（`FormalBio.DNAState`）与 `verification/categorical_diagrams.py`（`DNAEndChemistryState(topology, end5, end3, lesion)`，合法枚举集合定义于 `verification/lean_bio_kernel.py`）中，将 DNA 局部反应位点的离散资源状态统一形式化为**四元组**（无独立缺口长度字段）：

$$\mathcal{S}_{\mathrm{DNA}} = (\tau,\; e_{5'},\; e_{3'},\; \ell_{\mathrm{lesion}}) \in \mathrm{StrandTopology} \times \mathrm{End5Chem} \times \mathrm{End3Chem} \times \mathrm{LesionTag}$$

其中四个分量与真实代码枚举标识符逐字符严格对应如下：
- **链拓扑类** $\tau$（`topology` : `StrandTopology` / `VALID_STRAND_TOPOLOGIES`）：`intact_dsDNA` | `lesion_dsDNA` | `ap_site_dsDNA` | `nicked_dsDNA` | `gapped_dsDNA` | `ssDNA` | `r_loop` | `holliday_junction`；
- **$5'$ 末端化学基团** $e_{5'}$（`end5` : `End5Chem` / `VALID_END5_CHEM`）：`intact_5p` | `po4_5p` | `oh_5p` | `drp_5p` | `adenylated_5p`（分别对应完整磷酸二酯骨架无 $5'$ 断口、可连接游离 $5'$-磷酸、去磷酸化 $5'$-羟基、APE1 水解切口遗留的阻塞性 $5'$-脱氧核糖磷酸以及连接酶腺苷酸化 $5'$-中间态）；
- **$3'$ 末端化学基团** $e_{3'}$（`end3` : `End3Chem` / `VALID_END3_CHEM`）：`intact_3p` | `oh_3p` | `po4_3p` | `pua_3p`（分别对应完整磷酸二酯骨架无 $3'$ 断口、可延伸/可连接游离 $3'$-羟基、$\beta,\delta$-消除产生的阻塞性 $3'$-磷酸以及 $\beta$-消除产生的阻塞性 $3'$-磷酸-$\alpha,\beta$-不饱和醛）；
- **碱基损伤与修饰标签** $\ell_{\mathrm{lesion}}$（`lesion` : `LesionTag` / `VALID_LESION_TAGS`）：`none` | `uracil` | `oxog8` | `abasic` | `methyl_c5` | `methyl_n6`。

每个催化步骤在 `FormalBio.lean` 中被编码为带严格自由能单步耗散约束（`deltaGCenti < 0`，以 $0.01\ \mathrm{kcal/mol}$ 整数为单位）的契约 `EnzymeStepContract(stepId, input, output, deltaGCenti, dissipative)`（在 Python 层对应 `ElementaryEnzymaticMorphism(name, substrate, product, ...)`）。有序酶级联的可复合性谓词 `composable`（`composableChainBool`）要求相邻两步满足四元组全分量精确相等 `a.output == b.input`；链式求值函数 `executeChain` 仅在当前状态等于 `step.input` 时推进至 `step.output`，一旦前置末端化学或拓扑失配立即返回 `none`。

### 2.2 单功能与双功能碱基切除修复（BER）四步通路机器验证

记完整修复目标态为 `intactRepairedDNA = (intact_dsDNA, intact_5p, intact_3p, none)`。`FormalBio.lean` 与 `build_ber_end_chemistry_cascade_diagram` 对以下两条四步 BER 通路及三项非法跳步反例给出可判定机器证明（`by decide`）：

1. **单功能糖基化酶 BER 通路（`monofunctionalBER = [UDG, APE1, PolB_dRP_Lyase_Pol, DNA_Ligase]`）**：
   - `UDG`（`stepId = "UDG_EC_3.2.2.27"` / `UDG_Glycosylase_EC_3.2.2.27`，`EC 3.2.2.27`，Family 7 `dna_repair_glycosylases`，`deltaGCenti = -450` 即 $\Delta G = -4.5\ \mathrm{kcal/mol}$）：水解 N-糖苷键切除尿嘧啶损伤碱基生成无碱基 AP 位点，保持双链磷酸二酯骨架不断裂且 `lesion` 标记转为 `abasic`：
     `(lesion_dsDNA, intact_5p, intact_3p, uracil) -> (ap_site_dsDNA, intact_5p, intact_3p, abasic)`
   - `APE1`（`stepId = "APE1_AP_Endo_EC_3.1.25.1"` / `APE1_AP_Endonuclease_EC_3.1.25.1`，`EC 3.1.25.1`，**统一归属 Family 1 `nucleases_dnase`**，与 `Endo IV` `EC 3.1.21.2` 同属水解型 AP 核酸内切酶，`deltaGCenti = -500` 即 $\Delta G = -5.0\ \mathrm{kcal/mol}$）：在 AP 位点 $5'$ 侧水解磷酸二酯键，生成阻塞性 `drp_5p` 与催化延伸所需的 `oh_3p`（拓扑转为 `gapped_dsDNA`，`lesion` 清为 `none`）：
     `(ap_site_dsDNA, intact_5p, intact_3p, abasic) -> (gapped_dsDNA, drp_5p, oh_3p, none)`
   - `PolB_dRP_Lyase_Pol`（简称 `PolB`，`stepId = "PolB_dRP_Lyase_Pol_EC_2.7.7.7"` / `PolBeta_dRP_Lyase_Polymerase_EC_2.7.7.7`，DNA Polymerase $\beta$ `EC 2.7.7.7` + N 端 8-kDa dRP lyase 结构域 `EC 4.2.99.-`，Family 2 `dna_polymerases_rt`，`deltaGCenti = -750` 即 $\Delta G = -7.5\ \mathrm{kcal/mol}$）：以 `oh_3p` 为引物掺入单个 dNTP（`gapped_dsDNA -> nicked_dsDNA`），同时通过 8-kDa 结构域 Schiff 碱 $\beta$-消除切除 `drp_5p` 暴露可连接 `po4_5p`：
     `(gapped_dsDNA, drp_5p, oh_3p, none) -> (nicked_dsDNA, po4_5p, oh_3p, none)`
   - `DNA_Ligase`（`stepId = "DNA_Ligase_EC_6.5.1.1"`，`EC 6.5.1.1` / `6.5.1.2`，Family 3 `dna_ligases`，`deltaGCenti = -900` 即 $\Delta G = -9.0\ \mathrm{kcal/mol}$）：严格要求输入四元组精确等于 `(nicked_dsDNA, po4_5p, oh_3p, none)`，催化磷酸二酯键闭合还原 `intactRepairedDNA`：
     `(nicked_dsDNA, po4_5p, oh_3p, none) -> (intact_dsDNA, intact_5p, intact_3p, none)`
   - 对应 Lean 4 定理：`monofunctional_ber_composable`、`monofunctional_ber_restores_intact_dsDNA`、`monofunctional_ber_dissipative`（累计 `totalDeltaGCenti = -2600 < 0`）。

2. **双功能糖基化酶/AP 裂合酶 BER 通路（`bifunctionalBER = [NEIL1_Bifunctional_Lyase, APE1_3p_Phosphodiesterase, PolB_CleanGapFill, DNA_Ligase]`）**：
   - `NEIL1_Bifunctional_Lyase`（简称 `NEIL1`，`stepId = "NEIL1_EndoIII_EC_3.2.2.-_4.2.99.18"` / `NEIL1_EndoIII_Bifunctional_EC_3.2.2.-_4.2.99.18`，`EC 3.2.2.-` + `EC 4.2.99.18`，Family 7 `dna_repair_glycosylases`，`deltaGCenti = -520` 即 $\Delta G = -5.2\ \mathrm{kcal/mol}$）：切除 8-氧代鸟嘌呤（`oxog8`）并经 $\beta$-消除裂解 AP 位点 $3'$ 侧骨架，产生携带游离 `po4_5p` 与阻塞性 `pua_3p` 的缺口状态（注：若在 $\beta,\delta$-消除产生阻塞性 `po4_3p` 的分支下，则需由 Family 8 `dna_kinases_phosphatases_deaminases` 的 `PNKP` `EC 3.1.3.32` $3'$-磷酸酶清理为 `oh_3p`）：
     `(lesion_dsDNA, intact_5p, intact_3p, oxog8) -> (gapped_dsDNA, po4_5p, pua_3p, none)`
   - `APE1_3p_Phosphodiesterase`（`stepId = "APE1_3p_PDE_EC_3.1.25.1"` / `APE1_3p_Phosphodiesterase_EC_3.1.25.1`，`EC 3.1.25.1`，Family 1 `nucleases_dnase`，`deltaGCenti = -380` 即 $\Delta G = -3.8\ \mathrm{kcal/mol}$）：发挥 $3'$-磷酸二酯酶活性切除阻塞性 `pua_3p`，恢复可延伸 `oh_3p`：
     `(gapped_dsDNA, po4_5p, pua_3p, none) -> (gapped_dsDNA, po4_5p, oh_3p, none)`
   - `PolB_CleanGapFill`（`stepId = "PolB_CleanGapFill_EC_2.7.7.7"` / `PolBeta_CleanGapFill_EC_2.7.7.7`，`EC 2.7.7.7`，Family 2 `dna_polymerases_rt`，`deltaGCenti = -680` 即 $\Delta G = -6.8\ \mathrm{kcal/mol}$）：在已具备 `po4_5p` 与 `oh_3p` 的干净缺口上完成单核苷酸填补：
     `(gapped_dsDNA, po4_5p, oh_3p, none) -> (nicked_dsDNA, po4_5p, oh_3p, none)`
   - `DNA_Ligase`（`EC 6.5.1.1` / `6.5.1.2`，Family 3 `dna_ligases`，`deltaGCenti = -900` 即 $\Delta G = -9.0\ \mathrm{kcal/mol}$）：将 `(nicked_dsDNA, po4_5p, oh_3p, none)` 闭合为 `(intact_dsDNA, intact_5p, intact_3p, none)`。
   - 对应 Lean 4 定理：`bifunctional_ber_composable`、`bifunctional_ber_restores_intact_dsDNA`、`bifunctional_ber_dissipative`（累计 `totalDeltaGCenti = -2480 < 0`）。

3. **形式化拒绝非法末端跳步（Machine-Rejected Illegal Skips）**：
   - **未清理 `drp_5p` 跳步**（定理 `illegal_ber_skip_polb_not_composable`：`¬ composable [UDG, APE1, DNA_Ligase]`）：`APE1` 输出 `(gapped_dsDNA, drp_5p, oh_3p, none)`，因 `topology`（`gapped_dsDNA != nicked_dsDNA`）与 $5'$ 端化学基团（`drp_5p != po4_5p`）均不满足 `DNA_Ligase.input`，在 `Lean 4.12.0`（`FormalBio.lean`）与 Python `verify_dna_end_chemistry_cascade` 中被构造性判定为不可复合。
   - **未清理 `pua_3p` 跳步与 dRP 裂合酶错配**（定理 `illegal_ber_skip_ape1_3p_cleaning_not_composable`：`¬ composable [NEIL1_Bifunctional_Lyase, PolB_CleanGapFill]`，以及 `illegal_ber_neil1_into_drp_polb_not_composable`：`¬ composable [NEIL1_Bifunctional_Lyase, PolB_dRP_Lyase_Pol]`）：`NEIL1_Bifunctional_Lyase` 输出 `(gapped_dsDNA, po4_5p, pua_3p, none)`，因 $3'$ 端阻塞性 `pua_3p != oh_3p`（且对 `PolB_dRP_Lyase_Pol` 同时存在 `po4_5p != drp_5p`），跳过 `APE1_3p_Phosphodiesterase` 清理直接复合聚合酶或连接酶被内核形式化拒绝。

4. **软件证书锚定**：`verification/physics_certificate.py` 中的 `PhysicsVerificationCertificate.formal_biology_contract` 结构化记录通路末端化学核验结论、`lean_kernel_verified` 状态与公理集合审计摘要。

---

## 3. 支柱二：共形动力学区间包络函子与瞬态中间体稳态浓度上界合成定理

### 3.1 单酶共形动力学区间包络函子

设 $m$ 步酶级联反应共享非空生理缓冲窗口 $W = [\mathrm{pH}_{\mathrm{lo}}, \mathrm{pH}_{\mathrm{hi}}] \times [T_{\mathrm{lo}}, T_{\mathrm{hi}}] \times [I_{\mathrm{lo}}, I_{\mathrm{hi}}]$（由范畴余幺半群复制态射 $\Delta_W : W \to W^{\otimes m}$ 分发至各步）。对第 $k \in \{1, \dots, m\}$ 步候选酶，在满足标定集与测试集可交换性及有限样本量下界 $n_k \ge \lceil (1 - \alpha_k)/\alpha_k \rceil$（精确分位秩 $r_k = \lceil (n_k + 1)(1 - \alpha_k) \rceil \le n_k$，严禁端点向内舍入）的前提下，`ConditionAwareConformalKinetics` 输出边际覆盖率至少为 $1 - \alpha_k$ 的有界正有理数动力学包络 $\mathcal{E}_k$：

$$0 < V_{\max,k}^{\text{lo}} \le V_{\max,k} \le V_{\max,k}^{\text{hi}}, \qquad 0 < K_{M,k}^{\text{lo}} \le K_{M,k} \le K_{M,k}^{\text{hi}}, \qquad \Delta G_k^{\text{lo}} \le \Delta G_k \le \Delta G_k^{\text{hi}}$$

### 3.2 多步级联稳态通量、热力学单调耗散与瞬态中间体稳态浓度上界定理

考虑不可逆 Michaelis-Menten 串联酶级联 $S_0 \xrightarrow{E_1} I_1 \xrightarrow{E_2} \cdots \xrightarrow{E_{m-1}} I_{m-1} \xrightarrow{E_m} P$，单步速率方程为 $v_k([X]) = \frac{V_{\max,k}[X]}{K_{M,k} + [X]}$。在共同缓冲窗口 $W$ 内的非平衡稳态（$\frac{\mathrm{d}[I_k]}{\mathrm{d}t} = 0$）下，各步反应通量相等：$J = v_1([S]_0) = v_{k+1}([I_k]^*)$（$\forall k \in \{1, \dots, m-1\}$）。

**定理（共形级联稳态合成定理，`Lean 4.12.0` `omega` 精确有理通分算术 + `Z3 5.5.0`）**：若在包络乘积 $\prod_{k=1}^{m} \mathcal{E}_k$ 上满足以下三组精确有理不等式：
1. **下游清除容量严格占优条件**：对所有 $k \in \{1, \dots, m-1\}$，$V_{\max,k+1}^{\text{lo}} > V_{\max,k}^{\text{hi}}$；
2. **瞬态毒性中间体容量门禁**：对所有 $k \in \{1, \dots, m-1\}$ 及给定临界容许浓度阈值 $I_{\text{crit},k} > 0$，
   $$K_{M,k+1}^{\text{hi}} V_{\max,k}^{\text{hi}} \le I_{\text{crit},k}\left(V_{\max,k+1}^{\text{lo}} - V_{\max,k}^{\text{hi}}\right)$$
3. **热力学自由能单调耗散条件**：$\sum_{k=1}^{m} \Delta G_k^{\text{hi}} < 0$（且各步上界满足热力学方向约束）；

则在联合覆盖概率 $\mathbb{P}\left(\bigcap_{k=1}^{m} \mathcal{E}_k\right) \ge 1 - \sum_{k=1}^{m} \alpha_k$ 下，对任意正底物浓度 $[S]_0 > 0$，稳态解同时满足：

1. **稳态通量正下界（Steady-State Flux Lower Bound）**：
   $$J = v_1([S]_0) \ge \frac{V_{\max,1}^{\text{lo}} [S]_0}{K_{M,1}^{\text{hi}} + [S]_0} > 0$$
2. **吉布斯自由能单调耗散（Monotone Gibbs Free-Energy Dissipation）**：
   $$\sum_{k=1}^{m} \Delta G_k \le \sum_{k=1}^{m} \Delta G_k^{\text{hi}} < 0$$
3. **瞬态反应中间体稳态浓度上界（Steady-State Transient Intermediate Concentration Upper Bound）**：
   由 $J = \frac{V_{\max,k+1}[I_k]^*}{K_{M,k+1} + [I_k]^*}$ 解出 $[I_k]^* = \frac{K_{M,k+1} J}{V_{\max,k+1} - J}$；由于 $0 < J = v_1([S]_0) < V_{\max,1} \le \cdots \le V_{\max,k}^{\text{hi}} < V_{\max,k+1}^{\text{lo}} \le V_{\max,k+1}$ 且 $\frac{K_{M,k+1} J}{V_{\max,k+1} - J}$ 关于 $K_{M,k+1}$、$J$ 单调递增、关于 $V_{\max,k+1}$ 单调递减，必有：
   $$[I_k]^* \le \frac{K_{M,k+1}^{\text{hi}} V_{\max,k}^{\text{hi}}}{V_{\max,k+1}^{\text{lo}} - V_{\max,k}^{\text{hi}}} \le I_{\text{crit},k}$$

**机器证明编码机制**：将所有有理端点按公分母通分为正整数后，分式不等式在不引入任何浮点舍入误差的前提下等价化归为无除法整数线性/双线性算术命题，由 `Lean 4.12.0` 的 `omega` / 线性算术策略与 `Z3 5.5.0` 精确判定。该定理在 BER 多酶工程中用于严格限制细胞毒性单链切口与 `drp_5p`（$5'$-dRP）瞬态中间体的稳态堆积，并在双范式管线 Stage 1 中全面替代旧版未经实测标定的线性弯曲-Eyring 近似公式（`build_allosteric_dna_bending_coupling_diagram`）。

---

## 4. 支柱三：B-DNA 三维螺旋李群 $SE(3)$ 纤维拉回与 Marko-Siggia WLC 熵弹性自由能预筛

### 4.1 B-DNA 圆柱螺旋运动学、残差沟槽旋转角与双螺旋轴横向弦净空

多结构域嵌合酶（如上游催化域 $A$ 与下游沟槽夹持域 $B$ 通过柔性肽段连接）共结合同一双链 B-DNA 底物时，两个结构域之间的真实三维连接距离不仅取决于各自的碱基足迹 $f_A$ 与间隔碱基数 $\Delta b$，还受 B-DNA 双螺旋绕轴旋转、轴向平移以及上下游局部基序标架自身本征沟槽结合相位的耦合几何约束。

在标准 B-DNA 几何参数（每圈 $10.5\ \mathrm{bp} = \frac{21}{2}\ \mathrm{bp}$，轴向升距 $3.4\ \mathrm{\AA/bp}$，单碱基对螺旋扭转角 $\frac{360^\circ}{10.5} = \frac{240^\circ}{7}$）下，沿螺旋中心轴跨越 $n_{\mathrm{step}} = f_A + \Delta b$ 个碱基对时，与 `verification/connection_screen_z3.py`（`_signed_helical_phase_error_q` 与 `_se3_transform_local_bdna_port`）精确一致的特殊欧氏李群 $SE(3) = SO(3) \ltimes \mathbb{R}^3$ 螺旋轴向位移 $\Delta z$ 及折叠至 $[-180^\circ, 180^\circ)$ 的残差沟槽相位旋转角 $\Delta\theta$ 为：

$$\Delta z = 3.4(f_A + \Delta b)\text{ \AA}, \qquad \Delta\theta = \operatorname{wrap}_{[-180^\circ,\,180^\circ)}\!\left(\frac{240^\circ}{7}(f_A + \Delta b) - (\phi_B - \phi_A)\right)$$

其中 $\phi_A, \phi_B$（`dna_helical_phase_deg`）分别为上、下游局部 B-DNA 结合基序标架的本征沟槽相位角（当 $\phi_A = \phi_B = 0^\circ$ 时，$\Delta\theta$ 退化为几何螺旋总扭转角在 $[-180^\circ, 180^\circ)$ 上的对称折叠值）：

$$g(f_A + \Delta b) = \begin{pmatrix} R_z(\Delta\theta) & \mathbf{t}(\Delta z) \\ \mathbf{0}^\top & 1 \end{pmatrix} \in SE(3), \qquad R_z(\Delta\theta) = \begin{pmatrix} \cos\Delta\theta & -\sin\Delta\theta & 0 \\ \sin\Delta\theta & \cos\Delta\theta & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad \mathbf{t}(\Delta z) = \begin{pmatrix} 0 \\ 0 \\ \Delta z \end{pmatrix}$$

设结构域 $A$ 在自身局部 B-DNA 结合基序标架（`"local_bdna_motif"`）下的 C 端锚点坐标为 $\mathbf{p}_{A,\text{C}} \in \mathbb{R}^3$，结构域 $B$ 在自身局部 B-DNA 结合基序标架下的 N 端锚点坐标为 $\mathbf{p}_{B,\text{N}} \in \mathbb{R}^3$。通过 $g(f_A + \Delta b)$ 将下游锚点拉回至上游实验室参考系，得到三维拉回锚点与端到端欧氏跨度：

$$\tilde{\mathbf{p}}_{B,\text{N}}(\Delta b) = R_z(\Delta\theta)\,\mathbf{p}_{B,\text{N}} + \mathbf{t}(\Delta z), \qquad d(\Delta b) = \left\|\tilde{\mathbf{p}}_{B,\text{N}}(\Delta b) - \mathbf{p}_{A,\text{C}}\right\|_2$$

同时，为防止直线连接弦直接横穿 B-DNA 双螺旋主体造成蛋白连接肽与双链核酸骨架的重原子立体贯穿，`connection_screen_z3.py`（`_min_chord_transverse_axis_distance`，默认阈值 `min_helix_axis_clearance_a = 8.5` Å）显式校核三维连接弦在横向 $xy$ 平面（记 $\mathbf{p}_{A,\text{C},\perp}, \tilde{\mathbf{p}}_{B,\text{N},\perp}(\Delta b) \in \mathbb{R}^2$ 为横向投影，$r_{\mathrm{DNA,clr}} = 8.5\text{ \AA}$，$\Delta_{\mathrm{th}}$ 为温度窗口最坏热漂移裕度）上到 B-DNA 螺旋中心轴（$z$ 轴）的最小径向排斥净空：

$$r_{\perp,\min}^{\mathrm{chord}}(\Delta b) = \min_{u \in [0, 1]} \left\| (1 - u)\,\mathbf{p}_{A,\text{C},\perp} + u\,\tilde{\mathbf{p}}_{B,\text{N},\perp}(\Delta b) \right\|_2 \ge r_{\mathrm{DNA,clr}} + \Delta_{\mathrm{th}}$$

### 4.2 Marko-Siggia 蠕虫状链（WLC）熵弹性自由能精确解析积分

对含 $L_{\mathrm{link}}$ 个氨基酸残基的柔性连接肽（轮廓长度 $L_c = l_0 L_{\mathrm{link}}$，$l_0 \approx 3.6\text{--}3.8\ \mathrm{\AA/aa}$，持久长度 $l_p$，绝对温度 $T$），令无量纲伸展比 $x = d / L_c \in [0, 1)$。Marko-Siggia 蠕虫状链力-伸展本构关系为：

$$F_{\text{WLC}}(x) = \frac{k_B T}{l_p}\left[\frac{1}{4(1-x)^2} - \frac{1}{4} + x\right]$$

将 $F_{\text{WLC}}(s / L_c)$ 关于伸展坐标 $s \in [0, d]$（换元 $u = s / L_c \in [0, x]$，$\mathrm{d}s = L_c\,\mathrm{d}u$）执行精确解析积分，得到连接肽跨越三维拉回距离 $d$ 所需克服的构象熵弹性自由能代价：

$$\Delta G_{\text{WLC}}(d, L_c) = L_c \int_0^x \frac{k_B T}{l_p}\left[\frac{1}{4(1-u)^2} - \frac{1}{4} + u\right]\mathrm{d}u = \frac{k_B T L_c}{l_p}\left[\frac{x^2}{4(1-x)} + \frac{x^2}{2}\right]$$

`evaluate_se3_bdna_helical_pullback` 在离散候选网格 $(L_{\mathrm{link}}, \Delta b)$ 上联合检验：
1. 不可伸展轮廓上界 $x = d_{\mathrm{eff}}(\Delta b) / L_c \le x_{\max} < 1$ 与最小防碰撞间距下界 $d_{\min}(\Delta b) \ge d_{\mathrm{clr}}$；
2. 螺旋轴横向弦径向排斥净空 $r_{\perp,\min}^{\mathrm{chord}}(\Delta b) \ge r_{\mathrm{DNA,clr}} + \Delta_{\mathrm{th}}$（`min_helix_axis_clearance_a = 8.5` Å）与沟槽残差相位对齐容差 $|\Delta\theta| \le \theta_{\mathrm{tol}}$；
3. 熵弹性自由能上界 $\Delta G_{\text{WLC}}(d_{\mathrm{eff}}(\Delta b), L_c) \le \Delta G_{\text{WLC},\max}$（抑制因连接肽过度紧绷抵消结合自由能的嵌合构型）。

**证明与物理边界**：该算子提供刚体锚点 $SE(3)$ 螺旋几何与连续介质高分子统计力学层面的三维必要条件预筛，不能替代下游全原子蛋白-DNA 共折叠与活性口袋催化三联体/金属配位几何重排。

---

## 5. `Lean 4.12.0` 内核公理审计与七态科研完整性契约

为杜绝任何将启发式近似、未解析输出或跳过证明包装为“机器形式化已验证”的学术失真，`v1.0.0` 强制执行以下核验协议：

1. **真实内核退出码与公理白名单双重门禁**：
   - `verification/lean_bio_kernel.py` 调用外部 `lean`（`Lean 4.12.0`）二进制对 `verification/lean/FormalBio.lean`（或动态生成的定理义务文件）执行类型检查，并对每个目标定理追加 `#print axioms <theorem_name>`；
   - **唯当**子进程返回退出码 `0`，且解析出的全部依赖公理集合满足：
     $$\mathrm{Axioms}(\mathcal{T}) \subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$$
     （严禁出现 `sorryAx`、`Lean.ofReduceBool` 未审计外延或任何用户自定义 `axiom`）时，允许置 `lean_kernel_verified = True`。
2. **无 `lean` 二进制时的诚实降级**：
   - 若宿主机或容器环境未安装 `lean` 二进制，`verification/lean_bio_kernel.py` 必须返回 `execution_status = "not_executed"` 与 `lean_kernel_verified = False`；此时 Python `Z3 5.5.0`（依赖下界 `z3-solver>=4.13.0`）与 `fractions.Fraction` 路径可独立报告其有理算术/SMT 判定结果，但绝不可将 `lean_kernel_verified` 置为 `True`。
