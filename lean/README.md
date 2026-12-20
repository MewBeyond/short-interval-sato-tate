# Short-interval Sato–Tate bounds in Lean

[Article](../paper/main.pdf) · [Paper statements](Conventions.lean) · [Inputs](Angles/Input.lean) · [Replay driver](Kernel.lean) · [Verification transcript](verify.log)

This is a conditional formalization in Lean 4.24.0 with Mathlib v4.24.0. Its input consists of local Euler data, a unit-height count and a pointwise integrated explicit formula. All length estimates, the real supremum and the exceptional sets are derived. The analytic justification of the inputs for elliptic curves, including the use of the two RH hypotheses, is in the [article](../paper/main.tex).

## The three statements

Fix $`A>0`$ and a common absolute constant $`K\ge0`$ for zero counting. For real $`X\ge3`$, let $`E/\mathbb Q`$ be non-CM with $`N_E\le X^A`$. Assume RH for the Riemann zeta function and for all positive integer symmetric powers of $`E`$. Count only good primes $`p\nmid N_E`$. Write $`a_p=2\sqrt p\cos\vartheta_p`$, $`T=\log(2X)`$ and $`s_I=\sin u+\sin v`$.

The following declarations are in the namespace `Sato.Article`. In each statement the constants precede the choice of scale and curve. The numerical dependence on $`K`$ records the absolute constant in the analytic inputs.

* [`discrepancy`](Conventions.lean) takes the pointwise supremum over all real $`1\le h\le X`$ and all $`(u,v)\subseteq I\subseteq[u,v]`$ with $`0\le u\le v\le\pi`$. It proves the root mean square estimate on $`[X,2X]`$ for the logarithmically weighted discrepancy divided by
  ```math
  \sqrt h\,T^{5/2}+h^{3/4}s_I^{3/2}T^{3/2}.
  ```
  It also gives the common logarithmic exponents $`5/2`$ and $`10`$. The comparison includes the exact prime list, the indicator of the domain of integration, integrability, and agreement of the sets of values before taking their suprema.
* [`near_hasse`](Conventions.lean) provides a threshold $`X_0\ge3`$ and a single measurable exceptional set of size $`O_A(X/T^2)`$ for each $`X\ge X_0`$ and curve. All remaining $`y\in[X,2X]`$ work for every $`T^5\le h\le X`$. The two witnesses in $`(y,y+h]`$ are distinct, with opposite strict signs and positive trace defects at most $`2\sqrt X h^{-1/3}T^{5/3}`$. Each end cap of radius $`(T^5/h)^{1/6}\le\delta\le1`$ has an ordinary count between $`h\delta^3/(24576T)`$ and $`88004h\delta^3/T`$. The same set gives the weaker bound with $`T^{16}`$ for $`h\ge T^{60}`$. Both length ranges are nonempty above the threshold. These distance estimates leave open the exact extremal-prime conjecture.
* [`sign_gaps`](Conventions.lean) gives $`O_A(XT^3)`$ for the sum of squared gaps in the sorted good-prime list with either strict sign on $`[X,2X]`$. It includes both boundary gaps, with an empty list and repeated endpoints allowed. It also records the weaker internal-gap bound $`O_A(XT^5)`$.

## Formal boundary

The type [`Curve`](Angles/Basic.lean) presents a curve by its conductor, integer traces, angles and a proposition marking the non-CM case. Its validity requires a positive conductor, interior angles and the trace identity at good primes. Construction of the curve from a Weierstrass equation, point counting, Hasse's theorem, modularity, local and global functoriality, the RH assertions and the derivation by complex analysis of the input formula lie outside the Lean proof. The non-CM premise is explicit. Its arithmetic role is to justify the single pole term in degree zero.

[`DegreeInput E K m`](Angles/Results.lean) means that data satisfying [`Expansion.Valid`](Angles/Input.lean) exist for this degree. The outer statements take this premise separately at $`m=0`$ and for every $`m\ge1`$. They assert the implications for all data meeting these requirements. In particular, the names of the input predicates do not stand for formal definitions of the RH conjectures.

1. For $`d=m+1`$, the coefficients $`w`$ at good primes are $`\log p\,U_m(\cos\vartheta_p)`$. A nonzero term has $`n=p^j`$ with $`j\ge1`$ and $`|w(n)|\le d\log p`$. The $`d`$ archimedean shifts are nonnegative. The zeta instance uses shift two to omit the origin.
2. For each finite truncation of a list of real ordinates, counted with multiplicity, [`Density`](Angles/Height.lean) requires
   ```math
   \#\{i:|\gamma_i-t|\le1\}
   \le Kd\log\big(2N_E(m+2)(|t|+3)\big)
   \qquad(t\in\mathbb R).
   ```
3. With $`\rho_i=1/2+i\gamma_i`$, let $`R(t)=\sum_b t^{-b}/(t(1-t^{-2}))`$. For some real constants $`a,c`$, at each fixed real $`x\ge2`$ the following limit holds along the given finite truncations $`S_n`$.
   ```math
   \begin{aligned}
   &\sum_{k\le x}w(k)(x-k)_+ - \mathbf 1_{m=0}x^2/2
      +\Re\sum_{i\in S_n}\frac{x^{\rho_i+1}}{\rho_i(\rho_i+1)}
      +\int_2^x\int_2^v R(t)\,dt\,dv\\
   &\hspace{40mm}\longrightarrow a+cx.
   \end{aligned}
   ```
   There is no short length in this identity. No mode of convergence of the differentiated zero series is prescribed. The proof works even for a sequence of finite sets without a nesting assumption.

## Proof route

The table gives entry points in `Sato`. The [declaration list](Check.lean) also prints every named theorem signature and dependency report.

| Step | Files and declarations |
| --- | --- |
| Multiplicities, shells, two integrations of a phase and the quadratic form | [Frequency](Angles/Frequency.lean) `kernel_row`, [Gram](Angles/Gram.lean) `doubleGram`, [SchurForm](Angles/SchurForm.lean) `log_squares` |
| Low frequencies by integration, high frequencies by subtraction | [ShortIntegral](Angles/ShortIntegral.lean) `Budget.short_average`, [Band](Angles/Band.lean) `low_budget` and `high_budget` |
| Truncation independent of the number of bands | [BandCost](Angles/BandCost.lean) `price_total`, [Spectrum](Angles/Spectrum.lean) `zero_budget` |
| Difference of primitives and testing against the arithmetic step function | [Riesz](Angles/Riesz.lean) `raw_jump`, [Integrated](Angles/Integrated.lean) `model_jump`, [Pairing](Angles/Pairing.lean) `WeakZero.pair`, [Energy](Angles/Energy.lean) `weak_energy` |
| Removing bad primes and higher powers | [Saving](Angles/Saving.lean) `high_energy`, [Removed](Angles/Removed.lean) `removed_bound`, [Primary](Angles/Primary.lean) `selberg` and `through_cutoff` |
| Prefixes and right-hand measurability | [Blocks](Angles/Blocks.lean) `bits`, [RealPrefix](Angles/RealPrefix.lean) `real_prefix`, [Right](Angles/Right.lean) `moving_sup_measurable` |
| Two flat tests, weighted mass, odd periodic extension | [Tests](Angles/Tests.lean), [Lower](Angles/Lower.lean), [Mass](Angles/Mass.lean) `mass_error`, [Circle](Angles/Circle.lean), [Fifth](Angles/Fifth.lean) `periodic_fifth` |
| One and five integrations by parts and the infinite majorant | [Parts](Angles/Parts.lean), [Envelope](Angles/Envelope.lean) `coef_min`, [EnvelopeSum](Angles/EnvelopeSum.lean) `absolute_envelope` |
| Sine orthogonality, convergence and transfer | [Bessel](Angles/Bessel.lean), [Expansion](Angles/Expansion.lean) `expansion_limit`, [Transfer](Angles/Transfer.lean) `finite_transfer` |
| Resolution choice, integration and simultaneous supremum | [Scales](Angles/Scales.lean), [Averages](Angles/Averages.lean), [Maximum](Angles/Maximum.lean) |
| Caps and a common exceptional set | [Plateau](Angles/Plateau.lean), [Counts](Angles/Counts.lean), [Simultaneous](Angles/Simultaneous.lean), [Near](Angles/Near.lean) |
| Strict sign test and disjoint intervals in the gaps | [Sign](Angles/Sign.lean), [Nodes](Angles/Nodes.lean), [Packing](Angles/Packing.lean), [Gaps](Angles/Gaps.lean) |
| Assembly and independent statement comparison | [Results](Angles/Results.lean) and [Conventions](Conventions.lean) |

All the estimates after [`through_cutoff`](Angles/Primary.lean) use only $`0\le m\le\lceil(32X)^3\rceil`$ in the analytic bounds. The functions `P` and `S` use a prime pool through $`5X`$. On the required domains this is exactly the ordinary sum, as checked by `primes_iff` and `Article.selected_eq`. The infinite coefficient estimate controls its tail by the elementary prime bound.

## Rebuild and audit

Use the exact compiler in [lean-toolchain](lean-toolchain), the matching compiled Mathlib v4.24.0 and its package libraries. Supply only those library directories in `LEAN_PATH`. A Mathlib checkout with its compiled cache can expose them through `lake env`. Do not include previously compiled project modules. The script takes optional `-Lean` and `-MathlibPath` arguments for an explicit compiler and library search path.

From this directory in PowerShell 7 or Windows PowerShell 5.1 run

```powershell
.\verify.ps1 -HashesOnly
.\verify.ps1
```

The first invocation checks the SHA-256 inventory. The second checks it again, creates a fresh empty build directory under the sibling `work` directory, compiles the proof modules in dependency order and runs the statement and kernel checks. Compiled files and temporary files stay outside this source tree. The script removes its own temporary build directory after checking its location. If script execution is restricted by local policy, invoke the same file using a permitted PowerShell session.

* Each proof file is compiled with `--trust=0 -DwarningAsError=true`. [Check.lean](Check.lean) lists the definitions and signatures and checks the dependencies of each named proof, in source order.
* [Kernel.lean](Kernel.lean) reads the project module data, imports only the library dependencies into a separate environment at trust level zero, replays the declarations and checks that every recorded name is present. It rejects inconsistent repetitions. Equal compiler-generated theorem entries count once in the distinct total. It checks the union of dependencies of **all** replayed declarations against `propext`, `Classical.choice` and `Quot.sound`.
* The record contains 96 proof modules including `Conventions`, 533 named proof dependency lists, and 1,206 distinct declarations. The replay reads 926 theorem entries including generated ones, with six exact repetitions. The drivers are separate from the 96 modules.
* [files.sha256](files.sha256) covers every other file here, with relative names and LF line endings. The default invocation compares the generated transcript byte for byte with [verify.log](verify.log). The separate `-Refresh` mode regenerates the record and inventory after a source change. Use the default mode to check an existing copy.

See the [notices](../THIRD_PARTY_NOTICES.md) for the provenance of the verification drivers.
