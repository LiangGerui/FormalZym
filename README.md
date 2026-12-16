# FormalZym

**Pure Formal Compositional Theory: Zero-`sorryAx` Lean 4.12.0 + Z3 5.5.0 Proof Kernel, Bounded-Domain Symmetric Monoidal Categories, Discrete State-Transition Algebra, Split-Conformal Steady-State Rational Inequalities, and Cylindrical $SE(3)$ + Marko-Siggia WLC Geometric Envelopes.**

`FormalZym` 是纯粹的应用数学与形式化定理证明库：**零**蛋白质序列生成或拼接、**零**三维 PDB 结构打分、**零**生成重采样回跳闭环，运行时仅依赖 Python 标准库、`z3-solver>=4.13.0` 与外部 `Lean 4.12.0` 定理证明内核。

## 1. 目录结构

```text
FormalZym/
├── .agents/
│   ├── build/BUILD_AND_DEBUG.md                  # A 组纯数学形式化工程与 Lean 4/Z3 定理证明规范
│   └── audit/SCIENTIFIC_AUDIT.md                 # B 组零上下文独立数学证明、公理安全与保真桥审计规范
├── core/
│   └── enzymology.py                             # 抽象离散状态四元组分类表与 EC 前缀集合谓词（无氨基酸序列/3Di/PDB 代码）
├── verification/
│   ├── lean/FormalBio.lean                       # 零外部依赖的纯 Lean 4.12.0 核心定理库
│   ├── lean_bio_kernel.py                        # 防御纵深静态净化器、作用域精确 theorem 审计、128-bit EOF 哨兵、#print axioms 白名单校验与证明生成器
│   ├── categorical_diagrams.py                   # 有界域对称幺半群复制-丢弃范畴、精确有理仿射盒包含证明、离散状态链与共形稳态有理包络合成
│   ├── conformal_kinetics.py                     # 有限样本分裂共形精确有理分位秩与 IEEE-754 向外有向舍入区间标定器
│   └── connection_screen_z3.py                   # Z3 + Fraction 一维有理区间外包络、三维圆柱螺旋 SE(3) 坐标拉回、线段到轴最小净空与 Marko-Siggia WLC 解析积分
├── docs/
│   ├── Formal_Compositional_Enzymology_Spec.md   # 四大纯数学形式化模块规范
│   ├── Diagram_Proof_Scope.md                    # 有界分母有理表示与有限网格采样 vs. 全称证明边界声明
│   └── Proof_Roadmap_and_Open_Obligations.md     # 六项核心数学验证与 Lean 4 定理证明路线图（FP-01 .. FP-06）
├── scripts/
│   └── install_lean4_12_0.sh                     # 官方 Lean 4.12.0 内核安装脚本
├── SCIENTIFIC_INTEGRITY.md                       # 七态执行分类体系与零 sorryAx 公理审计宪章
└── tests/                                        # 纯数学形式化内核、范畴交换图、共形分位秩、SE(3)+WLC 与独立打包测试集
```

## 2. 快速安装与真实内核验证

```bash
pip install -e ".[dev]"
bash scripts/install_lean4_12_0.sh
export PATH="$HOME/.local/lean-4.12.0/bin:$PATH"

lean verification/lean/FormalBio.lean
python3 -W error::RuntimeWarning -c "from FormalZym.verification import verify_formal_bio_lean_kernel; print(verify_formal_bio_lean_kernel())"
python3 -W error::RuntimeWarning -m pytest -v
```
