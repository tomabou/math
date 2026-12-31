# Auditing the computation

The English paper derives the operation bounds in [Section 8](../paper/main.pdf#page=19) and the scalar height bounds in [Section 9](../paper/main.pdf#page=22). The corresponding [Japanese discussion](../paper/main-ja.pdf#page=21) starts on p. 21. The [correspondence table](Lean-map-ja.md) links the numerical bounds to their Lean definitions.

In [`fixed_coefficient_rank`](../Main.lean#L59), the rank hypothesis appears inside the implication about the returned value. The time bound applies to every input of the specified shape. The Lean parameters $r,c,n$ count rows, columns and variables.

## What is fixed before the input arrives?

For fixed coefficient rank bound $d$, [`cover_exists`](../BDReduction.lean#L125) supplies a test budget $s$ and a support threshold $L$. Both precede the field and dimensions in the theorem. The test list order [comes from this budget](../WSCertScore.lean#L80). The classical choice in [`Formula.ofPoly`](../WSFormula.lean#L61) depends only on a fixed integer polynomial. Each [formula](../WSFormula.lean#L18) uses zero, one, coordinates, negation, addition and multiplication.

The equalities in the main theorem bind the three program families to [`fieldProgram`](../AlgorithmField.lean#L102), [`directProgram`](../AlgorithmRational.lean#L88) over the rationals, and [`binaryProgram`](../BinaryRank.lean#L30). The field, shape and optional binary word width determine the code before the interpreter receives any matrix entries. The code cannot request a witness, a pivot or a table of successful points. The theorem establishes existence for each fixed $d$. It gives no bound on the cost of preparing the finite tests as $d$ varies.

## How are the variable loop counts and capacities obtained?

A [`Header.Plan`](../ModelPoly.lean#L101) is chosen before the dimensions. The two header programs read only the row count, column count, variable count and binary input width. Their [expression language](../ModelPoly.lean#L30) allows projections of these four numbers, natural literals, addition and multiplication. A literal $v$ costs $v+1$ steps. To multiply $a$ by $b$, the [interpreter](../ModelPoly.lean#L57) adds $b$ to a zero accumulator $a$ times. This takes [exactly $2+3a$ steps](../ModelPoly.lean#L48) after the operands have been computed.

Each header [returns a triple](../ModelPoly.lean#L83) consisting of the number $Q$ of score scans, grid length $g$ and scalar capacity $J$. Assembling it costs two pair constructions. The header peak records the largest natural value encountered, including the [output counters](../ModelPoly.lean#L90). [`Prepared`](../AlgorithmPlan.lean#L30) requires exact agreement with [the formulas used by the programs](../AlgorithmPlan.lean#L21) at every shape. The general and direct arithmetic versions use width zero, and direct arithmetic ignores $J$. The [binary run](../BinaryRank.lean#L76) uses the given input width. In all three cases the time theorem adds the header steps to the matrix program's steps.

## How is the matrix program charged?

[`Code`](../ModelMachine.lean#L151) enumerates the allowed instructions. In particular, the constructors contain no arbitrary function from input to output, no user-supplied running time, and no matrix rank, determinant or vector comparison primitive. [`Code.run`](../ModelMachine.lean#L196) is a total interpreter. Its recursion follows the finite syntax, with separate bounded recursions for loops and reductions. One [`Outcome`](../ModelMachine.lean#L42) records the value, step count and peak scalar height. The uniqueness assertions in the main theorem refer to this record.

* **Execution.** Composition passes on the value, adds steps and takes the larger peak. A branch runs its test and one alternative, with one extra step for the branch. Field arithmetic and zero testing each take one step. They record the heights of their scalar operands and results. Input heights are bounded separately. The field convention sets the inverse of zero to zero. [`Code.erase`](../ModelErase.lean#L82) proves that changing the height measurement preserves the value and step count.
* **Syntax.** [`Code.work`](../ModelWork.lean#L37) includes both alternatives and budgets for the body even when a loop has no iterations. It bounds [the number of primitive command occurrences](../ModelWork.lean#L56) and [the steps on every input](../ModelWork.lean#L117). [AlgorithmWork.lean](../AlgorithmWork.lean) bounds the static work for all three families. [`SyntaxBound.steps`](../Main.lean#L31) applies even to binary words that fail to encode a valid rational.

For example, [`table_cost`](../Examples.lean#L86) tabulates whether a given address equals each of two positions. It proves the two answers, 11 executed steps and a static bound of 15 directly from the definitions.

## What does a table cost?

A program can hold a handle to an array or a tuple. A [read](../ModelBasic.lean#L105) or [matrix read](../ModelBasic.lean#L123) uses one step for a single cell after computing its arguments. [Addresses](../ModelIndex.lean#L17) consist of finite counters, pairs and optional components. [Address equality](../ModelMachine.lean#L103) compares the components recursively.

If the address width is $w$ and the body at address $i$ uses $t_i$ steps, [tabulation](../ModelMachine.lean#L75) uses

$$
1+\sum_i(t_i+w+2).
$$

The width pays for address generation. The two other units pay for loop control and a write. [`table_fill`](../ModelEnum.lean#L321) identifies this rule with an explicit traversal and individual writes, including equality of costs and peaks. [`index_order`](../ModelEnum.lean#L311) checks completeness and absence of duplicates. A [scan](../ModelEnum.lean#L415) visits every address, retaining the first success. A [fold](../ModelEnum.lean#L382) also runs a combining program per address. [`issueFine_spec`](../ModelEnum.lean#L499) separates increment, comparison and branch in address generation at cost at most $4w+3$ per address.

Natural arithmetic consists of addition and truncated subtraction. A natural literal $v$ costs $v+1$ steps. The program uses counters for [pivot increments](../LACost.lean#L245), [observation counts](../WSCertScore.lean#L72) and [buffer indices and degrees](../SCArithmetic.lean#L96). There is no instruction to extract a digit from a counter or to convert a field element to an integer. [`Code.indexPeak` and `Code.Safe`](../ModelIndexBits.lean#L44-L91) track counter bit lengths through actual calls, including fold accumulators and individual address components. The initial matrix entries supply no counters. [`Counters`](../AlgorithmCounters.lean#L19) therefore bounds these lengths by the executed steps.

## How can a specification mention rank?

A [`Cert`](../ModelBackend.lean#L161) for a specification $f$ on a domain $P$ supplies a program for **every** verified [scalar implementation](../ModelBackend.lean#L48). Two obligations in [`Impl`](../ModelBackend.lean#L152) connect the abstract allowance $b$ to concrete code.

1. The static work is at most $b$ times the cost allowance of the scalar implementation.
2. If the implementation has capacity at least $b$, the program on concrete data representing $x$ with $P(x)$ returns a representation of $f(x)$. Its [execution record](../ModelBackend.lean#L27) meets the time and height bounds.

[Representation relations](../ModelCarrier.lean#L32) extend to pairs, options and arrays. They occur in proofs. The interpreter has no instruction to consult them. [`Cert.congr`](../ModelBackend.lean#L182) retains the same code and requires proof that the specifications agree on the domain. [`Cert.weaken`](../ModelBackend.lean#L168) requires proof that the new allowance is larger or equal. This is how a program built from scalar instructions can be certified against a specification mentioning mathematical rank.

## Follow one elimination and one rank phase

[Matrix multiplication](../ModelMatrix.lean#L190) materializes its operands and tabulates each output entry by a scalar sum of products. For an input matrix $M$ with $q$ columns, [`LA.solve`](../LASolve.lean#L50) initializes $G=0$ and runs $q$ passes. Each pass builds $R=M-MGM$ and two complementary projections. If the scan finds a pivot $u=R_{ij}$, [the update](../LAElimination.lean#L41) is

$$
G' = G + (I-GM)_{\ast j}\,u^{-1}(I-MG)_{i\ast}.
$$

Let $I,J$ be the selected rows and columns. The [pivot invariant](../LAElimination.lean#L102) puts the support of $G$ inside $J\times I$, and [the restricted matrix](../LAElimination.lean#L186) satisfies $G[J,I]=M[I,J]^{-1}$. The selected rows and columns of $R$ vanish. Every successful pass selects a new column, so the final residual is zero. [The output theorems](../LASolve.lean#L76) give rank, $MGM=M$, the ordinary inverse when it exists, and factors of width $d$ when the rank permits. [`certSolve`](../LACost.lean#L268) charges all $q$ scans, including scans after the final pivot. Its static bound also allows for an array update on each pass.

[Coefficient factorizations](../AlgorithmData.lean#L113) are computed once. Each of the $c$ phases starts from the current evaluation point. The [center search](../WSCertJourney.lean#L125) makes $Q$ scans, where $Q$ is the [upper bound on the score](../BDWatch.lean#L19). A [probe](../ModelProbe.lean#L170) checks regularity by elimination and multiplies by the computed inverse on success. [Nested tuple loops](../WSTuples.lean#L70) and [ordered tests](../WSCertScore.lean#L56) implement a score. For grid length $g$, the [sparse scan](../WSCertGrid.lean#L73) visits $(1+ng)^{L-1}$ command sequences. Each command skips or overwrites a coordinate. Duplicate outputs still cost separate trials. A [final scan in each phase](../AlgorithmCost.lean#L64) looks for a strict rank increase. [`certAnswer`](../AlgorithmCost.lean#L199) assembles all phases and the final numerical rank computation.

## Why do the bounds stay polynomial?

Scalar height measures the size of a numerator and denominator representing a value. It uses a [common fraction argument](../SCFraction.lean#L91) for integer bit bounds and polynomial degrees. Height at most $u$ means that both parts can be chosen with absolute value at most $2^u$ over the integers, or degree at most $u$ over the polynomial ring. Three facts keep these heights polynomial through repeated passes.

* [The inverse minor estimate](../LASize.lean#L27) bounds each entry of $G$ by $2(q+1)^3(u+1)$ in height whenever the original matrix of that call has height at most $u$. The [determinant bound](../SCFraction.lean#L141) controls sizes without computing a determinant expansion at run time.
* The [center search](../WSJourney.lean#L22) probes the same phase array at two cumulative displacements. [Each move](../WSJourney.lean#L91) increases the displacement height bound by at most the grid height bound plus one.
* [`phase_bound`](../AlgorithmCost.lean#L153) gives an additive increase for the evaluation point. Each new evaluation starts with the original coefficients.

[`PBound s f`](../ModelPoly.lean#L113) requires one fixed header expression computing $f(x)$ exactly for all $x$, and one polynomial in $s(x)$ bounding the sum of its steps and peak. Since the peak includes the result, [`PBound.bound`](../ModelPoly.lean#L121) gives an ordinary polynomial majorant. [`poly_answerCost`](../AlgorithmCost.lean#L250) builds these expressions at fixed search depths. [`plan_exists`](../AlgorithmPlan.lean#L38) combines three expressions per header and supplies the final time polynomials, including preparation of the input representations.

## Which operations are executed over the input field?

The general program uses $K(t)$ as the mathematical working field, even if $K$ is finite. [Passing to that field](../AlgorithmField.lean#L29) preserves the target rank. The [grid](../AlgorithmGrid.lean#L33) consists of distinct powers of $t$. [`certBuffers`](../AlgorithmField.lean#L61) constructs the input constants and grid as coefficient arrays over $K$.

Let $b$ be the [abstract search allowance](../AlgorithmField.lean#L94). At capacity $J=b+g$ a scalar occupies two arrays of $J+1$ coefficients. [`Rep`](../SCGCD.lean#L27) requires coprime polynomials and a nonzero denominator. Cross-products use twice the degree capacity. [Reduction and resizing](../SCGCD.lean#L74) preserve the value whenever its height fits. [`Dense.times` through `Dense.reduction`](../SCArithmetic.lean#L142-L209) charge for convolution, division and Euclidean reduction. [`simCost`](../SCSim.lean#L17) allows $100000(2J+2)^5$ base operations per simulated instruction. [`runField_spec`](../AlgorithmField.lean#L127) combines the preparation and search and relates this concrete run to the working-field answer.

## What is checked for rational numbers?

The direct arithmetic program receives rational coefficients and builds its [integer grid](../AlgorithmGrid.lean#L71) by summing indicators. The [syntax independence proof](../AlgorithmRational.lean#L80) and interpreter erasure theorem allow two estimates for the same program. Its [step bound](../AlgorithmRational.lean#L109) depends on $N=r+c+n$ alone. The [bit bound](../AlgorithmRational.lean#L147) is quantified after the run, for each $H$ bounding the input [reduced lengths](../SCInstances.lean#L73). It covers the input, arithmetic operands and results, [unreduced products and sums](../SCRational.lean#L41), and Euclidean remainders.

A separate binary program receives a sign and two $H$-bit magnitude words per cell. [Padding](../BinaryPad.lean#L75) is performed [cell by cell](../BinaryInput.lean#L38). Here $J$ is $H$ plus the [direct allowance](../AlgorithmRational.lean#L22) at input bound $H$. Each signed word has $2J+2$ magnitude bits. The [scalar circuits](../SCGates.lean#L23) use Boolean literals, projections, composition, pairs and branches. [Ripple arithmetic](../SCBits.lean#L101), [multiplication and division](../SCNat.lean#L21), [gcd](../SCWord.lean#L20) and [fraction reduction](../SCBinary.lean#L58) lead to a [cubic allowance](../SCBinaryCost.lean#L17) of $10^6(2J+3)^3$ per rational instruction.

The binary program uses `ZMod 2` as the field parameter of the general instruction type. [`binary_noField`](../BinaryRank.lean#L37) proves [syntactically](../ModelBackend.lean#L127) that it contains no field instructions, including in unreachable branches. [`binary_spec`](../BinaryRank.lean#L48) proves equality with the direct answer on encoded input, even without the coefficient rank promise. The binary bound retains the stated unit costs for index operations and individual cell accesses.
