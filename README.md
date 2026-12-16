# FormalZym

**Formal Compositional Enzymology, Zero-`sorryAx` Lean 4.12.0 + Z3 5.5.0 Proof Kernel, Split-Conformal Steady-State Cascade Kinetics, B-DNA $SE(3)$+WLC Helical Geometry, and Biophysical Verification Suite for DNA-Acting Enzymes.**

`FormalZym` 是从 `GLZymForge` 剥离并独立演进的纯形式化组合酶学与生物物理验证代码库（零大模型训练/ETL/DDP 依赖，仅依赖 Python `>=3.10`、`numpy`、`pyyaml`、`z3-solver>=4.13.0` 与外部 `Lean 4.12.0` 定理证明内核）。

## 1. 核心架构与目录布局

```text
FormalZym/
├── .agents/
│   ├── build/BUILD_AND_DEBUG.md                  # A 组形式化理论工程、Lean 4/Z3 定理证明与 PR 集成规范
│   └── audit/SCIENTIFIC_AUDIT.md                 # B 组零上下文独立形式化理论、公理安全与生化保真度审计规范
├── configs/
│   └── enzyme_families.yaml                      # 九大获批 DNA 作用酶家族 EC 边界、催化基序与金属辅因子配置
├── core/
│   ├── enzymology.py                             # 九大酶家族末端化学契约表 FAMILY_FORMAL_END_CHEMISTRY_SPECS、EC 生物安全防火墙与成熟链坐标编码
│   └── biophysics.py                             # 氨基酸序列复杂度、活性口袋三维 Cbeta/Calpha 几何、Poisson-Boltzmann/APBS 沟槽静电与 Gate-0 物理评估基元
├── verification/
│   ├── lean/FormalBio.lean                       # 零外部依赖的纯 Lean 4.12.0 形式化组合酶学核心定理库
│   ├── lean_bio_kernel.py                        # 防御纵深静态净化器、作用域精确 theorem 审计、128-bit EOF 哨兵、#print axioms 白名单校验与证明生成器
│   ├── categorical_diagrams.py                   # 对称幺半群复制-丢弃范畴、精确有理仿射域检验、BER 末端化学级联与共形动力学包络合成
│   ├── connection_screen_z3.py                   # Z3 + Fraction 一维外包络筛选、三维 B-DNA SE(3) 螺旋拉回、中心轴横向弦净空与 Marko-Siggia WLC 熵弹性自由能积分
│   ├── supervisor_revisit.py                     # IMMUTABLE_GATE0_THRESHOLDS 冻结阈值归因路由与 ConditionAwareConformalKinetics 精确分位秩共形标定器
│   ├── physics_certificate.py                    # 角色隔离预言机溯源、EC 3.2.2.22 生物安全硬防火墙、全树 isfinite 扫描与 PhysicsVerificationCertificate 签发
│   └── bio_fault_benchmark.py                    # 9 大酶家族 x 8 类变体（72 用例）单点生物物理故障注入与等价改写特异性基准
├── docs/
│   ├── Formal_Compositional_Enzymology_Spec.md   # 形式化组合酶学三大支柱数学规范
│   ├── Diagram_Proof_Scope.md                    # 有界分母有理表示与有限网格采样 vs. 全称证明边界声明
│   └── Proof_Roadmap_and_Open_Obligations.md     # 六项核心形式化理论验证与定理证明完善路线图（FP-01 .. FP-06）
├── scripts/
│   └── install_lean4_12_0.sh                     # 官方 Lean 4.12.0 内核工具链安装脚本
├── SCIENTIFIC_INTEGRITY.md                       # 七态执行分类体系与零 sorryAx 公理审计宪章
└── tests/                                        # 形式化内核、范畴交换图、共形动力学、SE(3)+WLC、物理证书与打包独立性测试集
```

## 2. 四大形式化验证层次

1. **有界域对称幺半群范畴与证明范围隔离（`FormalBio.lean` §1、`categorical_diagrams.py`）**：
   - 机器证明单态射域保持 $f(D_X) \subseteq D_Y$、子域拓宽传递复合 $f(D_X) \subseteq D_Y \subseteq D_{Y'}$、结合律、左右单位律、平行张量积以及余幺半群对角复制/终端丢弃；
   - 严格区分有界连续盒上的精确 `Fraction` 仿射域证明（`bounded_exact_affine_domain_check`）与非线性/回调有限网格采样检查（`finite_grid_check`，`universal_proof = False`）。
2. **支柱一：DNA $5'/3'$ 末端化学与链拓扑离散资源代数（`FormalBio.lean` §2、`core/enzymology.py`）**：
   - 以四元组 $\mathcal{S}_{\mathrm{DNA}} = (\tau, e_{5'}, e_{3'}, \ell_{\mathrm{lesion}})$ 与单步自由能严格耗散契约（$\Delta G < 0$）机器验证单功能与双功能四步碱基切除修复（BER）通路，并构造性证伪残留阻塞性 $5'$-dRP 或 $3'$-PUA 的非法跳步。
3. **支柱二：分裂共形动力学包络函子与稳态毒性中间体上界（`supervisor_revisit.py`、`FormalBio.lean` §3）**：
   - 基于精确有理分位秩 $r_k = \lceil (n_k + 1)(1 - \alpha_k) \rceil \le n_k$ 与向外有向浮点舍入（`math.nextafter`），在共同缓冲窗口与下游清除容量占优 $V_{\max,k+1}^{\text{lo}} > V_{\max,k}^{\text{hi}}$ 下演绎证明稳态通量正下界、$\sum_k \Delta G_k < 0$ 与瞬态细胞毒性中间体稳态浓度上界 $[I_k]^* \le I_{\text{crit},k}$（联合覆盖率 $\ge 1 - \sum_k \alpha_k$）。
4. **支柱三：B-DNA 三维螺旋李群 $SE(3)$ 纤维拉回与 Marko-Siggia WLC 预筛（`connection_screen_z3.py`）**：
   - 耦合一维精确有理/Z3 区间外包络筛选与三维圆柱螺旋刚体变换 $SE(3)$、双螺旋中心轴横向弦径向排斥净空（$\ge 8.5\text{ \AA} + \Delta_{\mathrm{th}}$）及 Marko-Siggia 蠕虫状链精确解析自由能积分 $\Delta G_{\text{WLC}}(d, L_c) = \frac{k_B T L_c}{l_p}\left[\frac{x^2}{4(1-x)} + \frac{x^2}{2}\right]$。

## 3. 快速安装与核验命令

```bash
pip install -e ".[verify,dev]"
bash scripts/install_lean4_12_0.sh
export PATH="$HOME/.local/lean-4.12.0/bin:$PATH"

# 1. 直接调用真实 Lean 4.12.0 内核编译并审计公理集合
lean verification/lean/FormalBio.lean
python3 -c "from FormalZym.verification import verify_formal_bio_lean_kernel; print(verify_formal_bio_lean_kernel())"

# 2. 运行测试集
python3 -W error::RuntimeWarning -m pytest
```
