# Maximal Sato–Tate Discrepancy in Short Intervals

> **状态声明 / Status:** 本仓库为 AI 协作研究预印本及配套 Lean 4.24.0 形式化开发，**尚未经过同行评审**。全部主定理均为**条件性定理**：假设 Riemann $`\zeta`$-函数与非 CM 椭圆曲线 $`E/\mathbb{Q}`$ 全部正整数次对称幂 $`L`$-函数 $`\mathrm{Sym}^m E`$（$`m \ge 1`$）的 Riemann 猜想（`RH` 与 `P3`），不使用任何额外扭转或 Rankin–Selberg RH 假设。
>
> *AI-collaborative research preprint and companion Lean 4.24.0 formalization (**not peer reviewed**). All main results are **conditional** on the Riemann Hypothesis for $`\zeta(s)`$ (`RH`) and for all positive integer symmetric powers $`\mathrm{Sym}^m E`$ ($`m \ge 1`$, `P3`) of a non-CM elliptic curve $`E/\mathbb{Q}`$, with no additional twisted or Rankin–Selberg RH assumptions.*

---

## 论文与源码 / Paper & Artifacts

* **论文 PDF（19 页 A4，Tectonic 零警告复现）**：[paper/main.pdf](paper/main.pdf)
* **论文 LaTeX 源码与编译说明**：[paper/main.tex](paper/main.tex) · [paper/README.md](paper/README.md)
* **Lean 4.24.0 形式化总览与核验入口**：[lean/README.md](lean/README.md) · [lean/Conventions.lean](lean/Conventions.lean) · [lean/verify.ps1](lean/verify.ps1) · [lean/verify.log](lean/verify.log)
* **第三方许可说明**：[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)

---

## 核心结果 / Main Results

固定 $`A > 0`$。对任意实数 $`X \ge 3`$ 与导子满足 $`N_E \le X^A`$ 的**非 CM** 椭圆曲线 $`E/\mathbb{Q}`$，记 $`T = \log(2X)`$。仅计好素数 $`p \nmid N_E`$，写 $`a_p = p + 1 - \#E(\mathbb{F}_p) = 2\sqrt{p}\cos\vartheta_p`$（$`0 < \vartheta_p < \pi`$）。对任意端点为 $`0 \le u \le v \le \pi`$ 的角区间 $`I \subseteq [0, \pi]`$（两端点可独立开闭，含单点与空区间），令

```math
s_I = \sin u + \sin v, \qquad
\mu(I) = \frac{2}{\pi}\int_u^v \sin^2 t\,dt, \qquad
P_I(y, h) = \sum_{\substack{y < p \le y + h \\ p \nmid N_E,\ \vartheta_p \in I}} \log p, \qquad
\mathcal{D}_I(y, h) = P_I(y, h) - h\mu(I).
```

* **Theorem 1（边界加权短区间 Sato–Tate 同时最大 $`L^2`$ 偏差 / Simultaneous maximal discrepancy）**：在 `P3` 与 `RH` 下，对每个 $`X \ge 3`$ 与满足 $`N_E \le X^A`$ 的非 CM 曲线 $`E/\mathbb{Q}`$，将对所有实数长度 $`1 \le h \le X`$ 和所有角区间 $`I \subseteq [0, \pi]`$ 的上确界取在积分**内部**，有一致界

```math
\left(\frac{1}{X}\int_X^{2X}
\sup_{\substack{1 \le h \le X \\ I \subseteq [0, \pi]\ \text{interval}}}
\frac{|\mathcal{D}_I(y, h)|^2}{(\sqrt{h}\,T^{5/2} + h^{3/4} s_I^{3/2} T^{3/2})^2}\,dy\right)^{1/2} \ll_A 1.
```

  特别地，对公共分母 $`(\sqrt{h} + h^{3/4} s_I^{3/2})^2`$，均方根为 $`O_A(T^{5/2})`$（从而推出 $`O_A(T^{10})`$）。

* **Theorem 2（双端同时近 Hasse 极值素数与角帽计数 / Simultaneous near-Hasse primes & cap counts）**：对所有充分大的 $`X \ge X_0(A) \ge 3`$ 与满足 $`N_E \le X^A`$ 的非 CM 曲线 $`E/\mathbb{Q}`$，存在单一可测例外起点集 $`\mathcal{E} = \mathcal{E}(X, E) \subseteq [X, 2X]`$，其测度 $`|\mathcal{E}| \ll_A X / T^2`$（且可取阈值使 $`|\mathcal{E}| \le X/2`$），使得对任意 $`y \in [X, 2X] \setminus \mathcal{E}`$ 并**同时对所有实数** $`T^5 \le h \le X`$，在 $`(y, y + h]`$ 内存在两个不同的好素数 $`p_+, p_- \nmid N_E`$，满足 $`a_{p_+} > 0`$、$`a_{p_-} < 0`$ 且

```math
0 < 2\sqrt{p_+} - a_{p_+} \le 2\sqrt{X}\,h^{-1/3} T^{5/3}, \qquad
0 < 2\sqrt{p_-} + a_{p_-} \le 2\sqrt{X}\,h^{-1/3} T^{5/3}.
```

  更精确地，对同样的 $`y, h`$ 并同时对所有角半径 $`(T^5/h)^{1/6} \le \delta \le 1`$ 及任一端点角帽 $`I`$（端点 $`0, \delta`$ 或 $`\pi - \delta, \pi`$，任意开闭约定），普通素数计数满足一致双边界

```math
\frac{h\delta^3}{24576\,T} \le \#\{p\ \text{prime} \mid y < p \le y + h,\ p \nmid N_E,\ \vartheta_p \in I\} \le \frac{88004\,h\delta^3}{T}.
```

  （特别地，对 $`T^{60} \le h \le X`$ 推出 $`O_A(\sqrt{X}\,h^{-1/3} T^{16})`$。即便在 $`h = X`$ 处距 Hasse 界的缺口仍随 $`X`$ 增长，因此本结果**不解决**精确极值素数猜想 $`a_p = \pm\lfloor 2\sqrt{p}\rfloor`$。）

* **Theorem 3（严格正/负迹素数的间隔平方和 / Squared gaps for each strict trace sign）**：对任意 $`X \ge 3`$、非 CM $`E/\mathbb{Q}`$（$`N_E \le X^A`$）与任一符号 $`\epsilon \in \{1, -1\}`$，将 $`[X, 2X]`$ 中满足 $`\epsilon a_p > 0`$ 的全部好素数升序记为 $`p_1, \ldots, p_K`$ 并补入端点 $`p_0 = X,\ p_{K+1} = 2X`$（$`a_p = 0`$ 不计入任一列表；空列表视为单个间隔 $`X`$），有一致界

```math
\sum_{i=0}^{K} (p_{i+1} - p_i)^2 \ll_A X T^3
```

  （从而内部间隔平方和满足 $`O_A(X T^5)`$）。

* **关键方法（Key techniques）**：
  1. **不假定逐点收敛的固定长度 Selberg 均方界**：利用两次积分后的 Riesz 显式公式与四点差分消去仿射常数，以有限步阶函数弱配对传递双层傅里叶正交与高低频带均方估计，并结合最大值与均值相乘节省高次素数幂的一层对数。
  2. **跨端点光滑奇延拓与五阶原函数正弦相消**：将内部光滑过渡偶延拓乘以 $`\sin t`$，借助一阶与五阶双频原函数直接给出更强的统一系数包络 $`|c_m(W)| \ll \frac{s + r}{m}\min\{1, (mr)^{-4}\}`$，并以双分辨率 $`M_0, M_1`$ 平衡得到不等对数幂 $`T^{5/2}`$ 与 $`T^{3/2}`$。
  3. **无前缀极大值的双端角帽几何求和与内支撑间隔打包**：通过 $`r_{H, j} = 2^j r_H`$ 的 $`2^{-6j}`$ 测度求和将所有角帽半径并入单一例外集；通过避开 $`a_p = 0`$ 的固定内支撑光滑测试打包不相交空窗，得到含首尾的 $`O_A(X T^3)`$ 间隔平方和。

---

## Lean 4.24.0 独立复现与校验摘要 / Lean 4.24.0 Verification

* **工具链**：Lean `4.24.0` + Mathlib `v4.24.0`，全部模块在干净空目录中以 `--trust=0 -DwarningAsError=true` 从源码编译。
* **规模与覆盖**：**98** 个 Lean 源文件（**8,552** 总行；**96** 个证明模块 / **6,950** 行、**197** 个显式定义/结构、**533** 份具名证明依赖清单、**1,206** 条独立声明与 **926** 条定理条目内核重放），**0** 个 `sorry` / `admit` / 自定义 `axiom` / `native_decide` / `unsafe` / 警告。
* **全局基础公理**：全部 1,206 条重放声明合集仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。
* **算术边界说明**：Lean 形式化从局部 Euler 数据（`Curve.Valid`、`E.nonCM`）、单位高度零点计数（`Density`）与逐点两次积分显式公式（`Expansion.Valid`）出发，在内核中**完整证明**了固定长度 Selberg 均方界（`selberg`、`through_cutoff`、`analytic_fixed` —— 不再作为外部假设！）、二进前缀极大不等式与实数上确界可测性、光滑过渡与五次分部积分系数包络、双分辨率优化、双端同时角帽计数与近 Hasse 见证以及严格符号间隔平方和；Weierstrass 曲线构造、模性、对称幂函子性与两项 RH 假设的复分析推导保留在论文中（见论文第 9 节与 [lean/README.md](lean/README.md)）。

独立复现命令（在 `lean/` 目录下，将 `LEAN_PATH` 或 `-MathlibPath` 指向已编译的 Mathlib `v4.24.0` 及其依赖库目录）：

```powershell
# PowerShell 7
pwsh -NoProfile -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Threads 6

# Windows PowerShell 5.1
powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Lean <path-to-lean.exe> -MathlibPath <mathlib-olean-dirs> -Threads 6
```

校验脚本自动检查全部 **103** 个文件的相对 SHA-256 清单、在临时目录以 `--trust=0 -DwarningAsError=true` 编译全部 96 个证明模块、运行 [Check.lean](lean/Check.lean) 与 [Kernel.lean](lean/Kernel.lean) 零信任重放，并逐字节比对 [verify.log](lean/verify.log)。

---

## 协作说明 / Credits

本仓库的 19 页 A4 论文与 98 个 Lean 4.24.0 源文件（8,552 行，533 条核验证明，1,206 条内核重放声明）由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成。

*Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: a 19-page A4 preprint and 98 Lean 4.24.0 source files (8,552 lines, 533 audited proofs, 1,206 kernel-replayed declarations).*

---

## License

MIT License. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
