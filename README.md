# FormalZym

一组相互独立的数学证明和数值核验工具。它们回答的问题不同：Lean 检查所写命题；Z3 检查有理系数的线性约束；Python 精确计算仿射有理式并对必要的浮点输出定向舍入。任何一项都不替代另一项，也不构成实证验证。

## 入口

| 要做什么 | 读取或调用 |
|---|---|
| 查看形式化陈述 | `verification/lean/` 中的 `FormalBio`、`TypedPaths`、`RationalBounds`、`GeometricRelaxation` 和 `ExactSplit` |
| 检查类型、拼接与每个仿射前缀 | `verification/categorical_diagrams.py` 中的 `CategoricalLawMorphism.from_exact_affine`、`verify_domain_admissibility` |
| 检查球与坐标盒，判断一个线性上界 | `verification/geometric_relaxation.py` 的 `check_ball_box_relaxation`、`check_ball_halfspace` |
| 计算分裂共形分位秩和外舍端点 | `verification/conformal_kinetics.py` 的 `Conformal` |
| 计算一对解析标量 | `verification/connection_screen_z3.py` 的能量和力函数。文件名是兼容名称，这两个函数不调用 Z3。 |
| 核对输入表示 | `core/enzymology.py` 的有限数值、JSON 解析；`verification/lean_bio_kernel.py` 的有理数转换。后者中的文本筛查不是 Lean 解析器或执行许可。 |

[数学合同](docs/Formal_Compositional_Enzymology_Spec.md) 列出命题、假设和反例。[图检查的边界](docs/Diagram_Proof_Scope.md) 解释精确结果、有限点检查和松弛后无法判定的区别。[开放义务](docs/Proof_Roadmap_and_Open_Obligations.md) 区分书面推导与尚需独立取得的证据。

## 本地核对

从单独、受信的环境开始。使用 Python ≥3.10 和能创建带 pip 的虚拟环境的系统，提前从可信来源准备项目依赖及 `dev` 依赖。构建后端及 wheel 须已安装，不能从本目录执行的 editable 导入推断安装包可用。把 `GLZYMFORGE_LEAN_BIN` 设为独立核实过的 Lean 4.12.0 **直接可执行文件**的绝对路径（兼容的环境变量名），把 `FORMALZYM_LEAN_SHA256` 设为事先独立取得的对应小写 SHA-256。不能对尚未信任的下载先取摘要再拿同一个摘要作认证。

在已准备好依赖、仅含本项目的隔离检出副本根目录中执行：

```bash
set -eu
: "${GLZYMFORGE_LEAN_BIN:?trusted direct binary required}"
: "${FORMALZYM_LEAN_SHA256:?independent digest required}"
printf '%s  %s\n' "$FORMALZYM_LEAN_SHA256" "$GLZYMFORGE_LEAN_BIN" | sha256sum --strict --check
"$GLZYMFORGE_LEAN_BIN" --version
for src in verification/lean/{FormalBio,ExactSplit,TypedPaths,RationalBounds,GeometricRelaxation}.lean; do
  "$GLZYMFORGE_LEAN_BIN" "$src"
done
PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 python -I -B -W error -m pytest -W error -p no:cacheprovider -v -ra
```

以上命令使用 Bash 和 GNU sha256sum；直接编译与严格解析是两组核验。测试固定五份源文件的字节和 72 条公开定理清单，检查每条传递公理和独立副本的末尾标记。测试还在新环境从本地 wheel 无依赖安装、检查包内代码和证明文件。**完整依赖核验另做**：在新构建副本使用 `pip wheel --no-index --no-deps --no-build-isolation`，将生成的 wheel 与核过摘要的兼容 `z3-solver>=4.13.0` wheel 装入另一全新环境，执行 `pip check`，从工作树外空目录用 `python -I -B` 核对模块来源、资源字节、真实求解器版本及查询。保留全部退出码、标准流、测试数和跳过数。测试失败或跳过不能视为完成。

### 独立复核 `TypedPaths` 的两项私有辅助证明

在同一已核验源文件与 Lean 4.12.0 二进制的隔离环境中，从该项目根目录执行下列命令。另建只追加两条查询的同名副本，不改原文件，不在该副本加入末尾标记。直接源的 23 行公开输出仍是基准；私有副本的前 23 行必须逐字相同，最后两行分别给出两个私有声明且无公理依赖。它们不计入 72 条公开报告，也不替代独立末尾标记。

```bash
set -eu
umask 077
: "${GLZYMFORGE_LEAN_BIN:?trusted direct binary required}"
: "${FORMALZYM_LEAN_SHA256:?independent digest required}"
printf '%s  %s\n' "$FORMALZYM_LEAN_SHA256" "$GLZYMFORGE_LEAN_BIN" | sha256sum --strict --check
proof_dir="$PWD/verification/lean"
src="$proof_dir/TypedPaths.lean"
pin=615b01d0ff6950706bc1d0a05b9c2aaa9764d8e990a40a3c4f4e44f1a26a256c
printf '%s  %s\n' "$pin" "$src" | sha256sum --strict --check
work=$(mktemp -d)
printf '证据目录：%s\n' "$work"
cat -- "$src" > "$work/TypedPaths.lean"
printf '\n#print axioms TypedPaths.app_nil\n#print axioms TypedPaths.app_assoc\n' >> "$work/TypedPaths.lean"
sha256sum -- "$src" "$work/TypedPaths.lean" > "$work/input.sha256"
run_typedpaths() {
  label="$1"
  status=0
  ( cd "$2" && "$GLZYMFORGE_LEAN_BIN" TypedPaths.lean ) > "$work/$label.stdout" 2> "$work/$label.stderr" || status=$?
  printf '%s\n' "$status" > "$work/$label.exit"
  test "$status" -eq 0 && test ! -s "$work/$label.stderr"
}
run_typedpaths direct "$proof_dir"
run_typedpaths private "$work"
test "$(wc -l < "$work/direct.stdout")" -eq 23
test "$(wc -l < "$work/private.stdout")" -eq 25
head -n 23 "$work/private.stdout" | cmp -- "$work/direct.stdout" -
printf '%s\n' \
  "'_private.TypedPaths.0.TypedPaths.app_nil' does not depend on any axioms" \
  "'_private.TypedPaths.0.TypedPaths.app_assoc' does not depend on any axioms" > "$work/expected-private.stdout"
tail -n 2 "$work/private.stdout" | cmp -- "$work/expected-private.stdout" -
sha256sum --strict --check "$work/input.sha256"
```

保留实际命令、版本、原文件与副本摘要、退出码和两个标准流；任何不符都不是复核通过。修改证明源时须按该版本的冻结清单重新核验，不能用旧校验值或改写原文件使检查通过。

仓内安装脚本是另一个有联网副作用的入口，并非上述离线步骤。Linux 安装除可执行文件摘要外，新下载还要求事先提供对应架构归档的 `FORMALZYM_LEAN_ARCHIVE_SHA256`。托管流程保持原有 PR 与主分支事件，显式检出事件提交。其运行投影只排除三份不参与运行的治理 Markdown（两份审核预设和科学完整性说明）；受保护文件仍保存在 Git 树中，README、全部代码、测试及证明均保留。托管验证使用事先核对过的 Linux x86-64 Lean 归档及可执行文件摘要，并以哈希锁定的二进制 Python 依赖，下载后从本地轮包目录安装。分开的轮包来源检查与完整依赖核验均列为托管必过检查：第二项在工作树外的全新环境离线安装已验项目 wheel 与锁定 Z3 wheel，核对依赖、安装来源与证明字节，再对真实求解器执行可区分的有理数检查。归档官方元数据没有独立发布者摘要；锁定值约束实际使用的字节，并不是远端托管流程已执行、发布者独立认证或生产环境已通过的声明。
