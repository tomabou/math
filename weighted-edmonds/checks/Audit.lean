import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent
import WeightedEdmonds
import Lean.Util.CollectAxioms

/-!
# 重み付き行列式の次数と計算モデルの照合

証明パッケージのルートで lake build を済ませてから、このファイルを使って
lake env lean -DwarningAsError=true checks/Audit.lean
を実行できます。主定理の証明から独立した検証用ファイルです。

* 固定の命令集合と実行器の依存関係を調べる。
* 生の入力と係数によって主定理を書き下す。
* Mathlib の次数、単項式台における最大値との同値性を示す。
* 退化例、有理数、標数による相殺、有限体、命令の数え方を検証する。
-/

section
open Lean

/- Independent check of the public computation model. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some (.inductInfo op) := env.find? ``Cost.Op | throwError "missing instruction type"
  unless op.ctors.length == 28 do throwError "unexpected instruction alphabet"
  for ctor in op.ctors do
    let some (.ctorInfo c) := env.find? ctor | throwError "missing instruction {ctor}"
    unless c.numFields == 0 && c.numParams == 0 && c.type.isConstOf ``Cost.Op do
      throwError "instruction {ctor} carries data"
  logInfo "All 28 instruction codes are nullary."
  let some (.inductInfo prog) := env.find? ``Cost.Prog | throwError "missing program type"
  unless prog.ctors.length == 6 do throwError "unexpected program constructor count"
  for ctor in prog.ctors do
    let some (.ctorInfo c) := env.find? ctor | throwError "missing constructor {ctor}"
    let mut ty := c.type
    for _ in [:c.numFields] do
      let .forallE _ dom body _ := ty | throwError "bad arity {ctor}"
      unless dom.isConstOf ``Cost.Op || dom.isConstOf ``Cost.Prog do
        throwError "unexpected data type in {ctor}"
      ty := body
    unless ty.isConstOf ``Cost.Prog do throwError "bad result type of {ctor}"
  logInfo "Programs contain only subprograms and opcodes."
  for target in [``Cost.Trace.execute,``Cost.Trace.Event.result,``RCost.Strong.input] do
    let (_,st) := ((CollectAxioms.collect target).run env).run {}
    for excluded in [``Cost.Op.steps,``Cost.Prog.run,``Cost.Prog.table,``Cost.Prog.count,
        ``Cost.Result,``Cost.Result.time,``Cost.Result.peak,``Cost.Val.height,
        ``Cost.Trace.Event.height,``Cost.nb,``Cost.ib,
        ``RCost.Raw.rk,``RCost.Raw.header,``RCost.Raw.bits,``RCost.Raw.encode,
        ``RCost.Degree,``WScaling.Polynomial.weightedPencil] do
      if st.visited.contains excluded then throwError "{target} depends on {excluded}"
    logInfo m!"{target} is independent of accounting, headers, rank witnesses and objective."
#print axioms WeightedEdmonds.strong_degree

end

/- A direct test of the public statement, unfolding the encoding, rank condition,
matrix entries, Laurent coefficients and rational bit measures. -/
noncomputable section
namespace Independent
open Cost

def input {K : Type} {n m : ℕ} (C : Matrix (Fin m) (Fin m) K)
    (A : Fin n → Matrix (Fin m) (Fin m) K) (w : Fin n → ℤ) : Val K :=
  .pair (.nat n) (.pair (.nat m) (.pair (.vec n fun i => .int (w i))
    (.pair (.vec m fun i => .vec m fun j => .fld (C i j))
      (.vec n fun k => .vec m fun i => .vec m fun j => .fld (A k i j)))))

def L (a : ℕ) := Nat.log 2 a + 1
def Q (x : ℚ) := L x.num.natAbs + 1 + L x.den

theorem all_inputs (d : ℕ) :
    ∃ (p : Prog) (c e : ℕ),
      (∀ (K : Type) [Field K] (n m : ℕ) (C : Matrix (Fin m) (Fin m) K)
          (A : Fin n → Matrix (Fin m) (Fin m) K) (w : Fin n → ℤ),
         (∀ i, Matrix.rank (A i) ≤ d) →
        let z := Trace.execute p (input C A w)
        let D : AddMonoidAlgebra (MvPolynomial (Fin n) K) ℤ :=
          Matrix.det (Matrix.of fun i j => AddMonoidAlgebra.single 0 (MvPolynomial.C (C i j)) +
            ∑ k, AddMonoidAlgebra.single (w k)
              (MvPolynomial.X k * MvPolynomial.C (A k i j)))
        z.events.length ≤ (n+m+2)^c ∧ z.Safe ∧
          ((D = 0 ∧ z.out = .pair (.nat 0) (.int 0)) ∨
           (∃ a : ℤ, D a ≠ 0 ∧ (∀ b > a, D b = 0) ∧ z.out = .pair (.nat 1) (.int a)))) ∧
      (∀ (n m : ℕ) (C : Matrix (Fin m) (Fin m) ℚ)
          (A : Fin n → Matrix (Fin m) (Fin m) ℚ) (w : Fin n → ℤ),
         (∀ i, Matrix.rank (A i) ≤ d) →
        let z := Trace.execute p (input C A w)
        let b := L n + L m + (∑ k, (L (w k).natAbs + 1)) +
            (∑ i, ∑ j, Q (C i j)) + ∑ k, ∑ i, ∑ j, Q (A k i j)
        z.out.height Q ≤ (b+2)^e ∧
          ∀ a ∈ z.events, a.arg.height Q ≤ (b+2)^e ∧ a.result.height Q ≤ (b+2)^e) := by
  obtain ⟨p,c,e,h,r⟩ := WeightedEdmonds.strong_degree d
  refine ⟨p,c,e,?_,?_⟩
  · intro K _ n m C A w ha
    obtain ⟨v,hv,hD,hc,hs,_⟩ := h K ⟨n,m,C,A,w,ha⟩
    refine ⟨hc,hs,?_⟩
    cases v with
    | none => exact Or.inl ⟨hD,hv⟩
    | some a => exact Or.inr ⟨a,hD.1,hD.2,hv⟩
  · intro n m C A w ha
    exact r ⟨n,m,C,A,w,ha⟩

#print axioms all_inputs
end Independent

end


/-!
Optional audit of the result specification against Mathlib's standard
degree functions. This file is independent of the algorithmic proofs.
-/
noncomputable section
namespace DegreeAudit
open WScaling.Polynomial

variable {n m : ℕ} {K : Type} [Field K]

theorem laurent (P : Laurent n K) (z : Option ℤ) :
    RCost.Degree P z ↔ LaurentPolynomial.degree P = z := by
  cases z with
  | none => exact LaurentPolynomial.degree_eq_bot_iff.symm
  | some a =>
    change (P a ≠ 0 ∧ ∀ b, a < b → P b = 0) ↔ P.support.max = (a : WithBot ℤ)
    constructor
    · rintro ⟨ha,h⟩
      refine le_antisymm (Finset.sup_le ?_) (Finset.le_max (Finsupp.mem_support_iff.mpr ha))
      intro b hb
      exact WithBot.coe_le_coe.mpr (le_of_not_gt fun hlt =>
        Finsupp.mem_support_iff.mp hb (h b hlt))
    · intro h
      refine ⟨Finsupp.mem_support_iff.mp (Finset.mem_of_max h),?_⟩
      intro b hb
      by_contra hne
      exact Finset.notMem_of_max_lt hb h (Finsupp.mem_support_iff.mpr hne)

theorem standard (p : Polynomial (MvPolynomial (Fin n) K)) :
    LaurentPolynomial.degree p.toLaurent = WithBot.map Int.ofNat p.degree := by
  by_cases h : p = 0
  · simp [h]
  have e : p.support.max = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree h
  rw [LaurentPolynomial.degree, LaurentPolynomial.toLaurent_support,
    Polynomial.degree_eq_natDegree h]
  change _ = ((p.natDegree : ℤ) : WithBot ℤ)
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_max ?_)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact WithBot.coe_le_coe.mpr (Int.ofNat_le.mpr (Finset.le_max_of_eq hj e))
  · exact Finset.mem_map.mpr ⟨_,Finset.mem_of_max e,rfl⟩

def pencilNat (C : Matrix (Fin m) (Fin m) K) (A : Fin n → Matrix (Fin m) (Fin m) K)
    (w : Fin n → ℕ) : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial (Fin n) K)) :=
  Matrix.of fun i j => Polynomial.C (MvPolynomial.C (C i j)) +
    ∑ k, Polynomial.C (MvPolynomial.X k * MvPolynomial.C (A k i j)) * Polynomial.X ^ w k

theorem ordinary (C : Matrix (Fin m) (Fin m) K) (A : Fin n → Matrix (Fin m) (Fin m) K)
    (w : Fin n → ℕ) (z : Option ℤ) :
    RCost.Degree (weightedPencil C A (fun i => (w i : ℤ))).det z ↔
      WithBot.map Int.ofNat (Polynomial.degree (pencilNat C A w).det) = z := by
  have e : Polynomial.toLaurent (pencilNat C A w).det =
      (weightedPencil C A (fun i => (w i : ℤ))).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j : 1
    change Polynomial.toLaurent (pencilNat C A w i j) = _
    simp only [pencilNat, Matrix.of_apply, weightedPencil, map_add, map_sum,
      Polynomial.toLaurent_C, Polynomial.toLaurent_C_mul_X_pow,
      ← LaurentPolynomial.single_eq_C_mul_T]
    rfl
  rw [laurent, ← e, standard]

theorem bySupport (C : Matrix (Fin m) (Fin m) K) (A : Fin n → Matrix (Fin m) (Fin m) K)
    (w : Fin n → ℤ) :
    LaurentPolynomial.degree (weightedPencil C A w).det =
      (pencil C A).det.support.sup (fun a => ((∑ i, w i * (a i : ℤ) : ℤ) : WithBot ℤ)) := by
  rw [← weight_pencil_det]
  generalize (pencil C A).det = g
  by_cases h : g = 0
  · simp [h]
  obtain ⟨a,ha,he,hm⟩ := Isolation.peak h w
  have htop : LaurentPolynomial.degree (weight w g) = (Isolation.top g w : WithBot ℤ) :=
    (laurent _ _).mp (Isolation.is_degree h w)
  rw [htop]
  apply le_antisymm
  · rw [← he, dot_sum]
    exact Finset.le_sup (f := fun b : Fin n →₀ ℕ =>
      ((∑ i, w i * (b i : ℤ) : ℤ) : WithBot ℤ)) ha
  · apply Finset.sup_le
    intro b hb
    apply WithBot.coe_le_coe.mpr
    simpa only [dot_sum] using hm b hb

#print axioms bySupport

#print axioms laurent
#print axioms ordinary

end DegreeAudit

end

noncomputable section
namespace Check
open WScaling WScaling.Polynomial Cost Cost.Trace RCost MvPolynomial
open scoped Classical

theorem omitted {K : Type} [Field K] {n m : ℕ} (D : Square m K) (w : Weight n) :
    Degree (weightedPencil D (fun _ : Fin n => 0) w).det
       (if D.det = 0 then none else some 0) := by
  have e : pencil D (fun _ : Fin n => 0) = D.map (C : K →+* Poly n K) := by
    apply Matrix.ext
    intro i j
    simp [pencil,entry]
  have hmap : (D.map (C : K →+* Poly n K)).det = C D.det :=
    ((C : K →+* Poly n K).map_det D).symm
  rw [← weight_pencil_det, e,hmap,weight_C]
  by_cases h : D.det = 0
  · rw [if_pos h, Degree, h]
    simp
  · rw [if_neg h, Degree]
    constructor
    · rw [AddMonoidAlgebra.single_apply, if_pos rfl]
      simp [h]
    · intro a ha
      rw [AddMonoidAlgebra.single_apply,if_neg (ne_of_lt ha)]

theorem empty {K : Type} [Field K] {n : ℕ} (D : Square 0 K)
    (A : Fin n → Square 0 K) (w : Weight n) :
    Degree (weightedPencil D A w).det (some 0) := by
  rw [Matrix.det_isEmpty,AddMonoidAlgebra.one_def,Degree]
  constructor
  · rw [AddMonoidAlgebra.single_apply,if_pos rfl]; exact one_ne_zero
  · intro a ha
    rw [AddMonoidAlgebra.single_apply,if_neg (ne_of_lt ha)]

theorem edges (d : ℕ) :
    ∃ p : Prog, ∀ (K : Type) [Field K], ∀ x : Raw d K,
    (x.m = 0 → (execute p (Strong.input x)).out = output K (some 0)) ∧
    ((x.n = 0 ∨ ∀ i, x.A i = 0) →
      (execute p (Strong.input x)).out = output K (if x.C.det = 0 then none else some 0)) := by
  obtain ⟨p,_,_,hp,_⟩ := WeightedEdmonds.strong_degree d
  refine ⟨p,?_⟩
  intro K _ x
  obtain ⟨z,ho,hd,_⟩ := hp K x
  constructor
  · intro he
    rw [ho]
    apply congrArg (output K)
    apply degree_unique hd
    rcases x with ⟨n,m,D,A,w,r⟩
    change m = 0 at he
    subst m
    exact empty D A w
  · intro ha
    have ea : x.A = fun _ => 0 := by
      funext i
      rcases ha with hn|ha
      · have hi := i.isLt
        omega
      · exact ha _
    rw [ea] at hd
    exact ho.trans (congrArg (output K) (degree_unique hd (omitted x.C x.w)))

#print axioms edges
end Check

end

noncomputable section
namespace Sanity
open WScaling WScaling.Polynomial Cost Cost.Trace RCost MvPolynomial

def data (c : ℚ) (w : ℤ) : Raw 2 ℚ where
  n := 1
  m := 2
  C := Matrix.of fun i j => if i = 1 ∧ j = 1 then c else 0
  A := fun _ => Matrix.of fun _ _ => 1
  w := fun _ => w
  rk := fun _ => Matrix.rank_le_width _

theorem direct (c : ℚ) (w : ℤ) :
    (weightedPencil (data c w).C (data c w).A (data c w).w).det =
    AddMonoidAlgebra.single w (X (0 : Fin 1) * C c) := by
  rw [Matrix.det_fin_two]
  simp only [data,weightedPencil, Matrix.of_apply, Fin.sum_univ_one, zero_ne_one,
    false_and, and_false, if_false, and_self, if_true, map_zero, map_one, mul_one,
    AddMonoidAlgebra.single_zero,zero_add]
  rw [mul_add,add_sub_cancel_right,AddMonoidAlgebra.single_mul_single,add_zero]

theorem spec (w : ℤ) (c : ℚ) :
    Degree (weightedPencil (data c w).C (data c w).A (data c w).w).det
       (if c = 0 then none else some w) := by
  rw [direct]
  by_cases h : c = 0
  · rw [if_pos h, Degree, h]
    simp
  · rw [if_neg h, Degree]
    constructor
    · rw [AddMonoidAlgebra.single_apply, if_pos rfl]
      simp [h]
    · intro a ha
      rw [AddMonoidAlgebra.single_apply,if_neg (ne_of_lt ha)]

theorem tested :
    ∃ p : Prog, ∀ c : ℚ, ∀ w : ℤ, (execute p (Strong.input (data c w))).out =
        output ℚ (if c = 0 then none else some w) := by
  obtain ⟨p,_,_,hp,_⟩ := WeightedEdmonds.strong_degree 2
  refine ⟨p,?_⟩
  intro c w
  obtain ⟨z,ho,hd,_⟩ := hp ℚ (data c w)
  exact ho.trans (congrArg (output ℚ) (degree_unique hd (spec w c)))

#print axioms tested
end Sanity

end

/-!
A two-dimensional example for the full field-uniform statement.
The term of weight 2w cancels precisely in characteristic two.
The surviving term then has weight -w.
-/
noncomputable section
namespace SignedCancellation
open WScaling WScaling.Polynomial Cost Cost.Trace RCost MvPolynomial
open scoped Classical

def blocks (K : Type) [Field K] (i : Fin 2) : Square 2 K :=
  Matrix.of fun p q =>
    if i = 0 then (if p = 1 ∧ q = 0 then -1 else 1)
    else (if p = 1 ∧ q = 1 then 1 else 0)

def weights (w : ℤ) : Weight 2 := fun i => if i = 0 then w else -(2*w)

def data (K : Type) [Field K] (w : ℤ) : Raw 2 K where
  n := 2
  m := 2
  C := 0
  A := blocks K
  w := weights w
  rk := fun _ => Matrix.rank_le_width _

theorem factor {K : Type} [Field K] (x y : Laurent 2 K) :
    x * (x + y) - x * (-x) = x * x + x * x + x * y := by
  ring

theorem direct (K : Type) [Field K] (w : ℤ) :
    (weightedPencil 0 (blocks K) (weights w)).det =
      AddMonoidAlgebra.single (2*w) (C (2:K) * (X (0 : Fin 2) * X 0)) +
      AddMonoidAlgebra.single (-w) (X (0 : Fin 2) * X 1) := by
  rw [Matrix.det_fin_two]
  simp only [blocks, weights, weightedPencil, Matrix.of_apply, Matrix.zero_apply,
    Fin.sum_univ_two, zero_ne_one, one_ne_zero, false_and, and_false, if_false, and_self,
    if_true, map_zero, map_one, map_neg, mul_neg, mul_zero, mul_one,
    AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_neg, zero_add, add_zero]
  rw [factor]
  simp only [AddMonoidAlgebra.single_mul_single]
  rw [← AddMonoidAlgebra.single_add, show w+w=2*w by omega, show w + -(2*w) = -w by omega]
  rw [show (2:K) = 1+1 by exact one_add_one_eq_two.symm, map_add, map_one, add_mul, one_mul]

theorem at_degree {K : Type} [Field K] (a b u : ℤ) (x y : Poly 2 K) :
    (AddMonoidAlgebra.single a x + AddMonoidAlgebra.single b y : Laurent 2 K) u =
      (if a=u then x else 0) + (if b=u then y else 0) := by
  change (Finsupp.single a x + Finsupp.single b y : ℤ →₀ Poly 2 K) u = _
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]

theorem spec (K : Type) [Field K] (w : ℤ) (hw : 0 < w) :
    Degree (weightedPencil 0 (blocks K) (weights w)).det
      (some (if (2 : K) = 0 then -w else 2*w)) := by
  rw [direct, Degree]
  by_cases h : (2:K) = 0
  · rw [if_pos h]
    constructor
    · rw [at_degree, if_neg (show 2*w ≠ -w by omega), if_pos rfl, zero_add]
      exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    · intro a ha
      rw [at_degree, if_neg (ne_of_lt ha), h, map_zero, zero_mul, ite_self, add_zero]
  · rw [if_neg h]
    constructor
    · rw [at_degree, if_pos rfl, if_neg (show -w ≠ 2*w by omega), add_zero]
      exact mul_ne_zero (C_ne_zero.mpr h) (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    · intro a ha
      rw [at_degree, if_neg (ne_of_lt ha), if_neg (show -w ≠ a by omega), add_zero]

theorem same_program :
    ∃ (p : Prog) (c : ℕ), ∀ (K : Type) [Field K], ∀ w : ℤ, 0 < w →
      let run := execute p (Strong.input (data K w))
      run.out = output K (some (if (2 : K) = 0 then -w else 2*w)) ∧
      run.events.length ≤ 6^c := by
  obtain ⟨p,c,_,hp,_⟩ := WeightedEdmonds.strong_degree 2
  refine ⟨p,c,?_⟩
  intro K _ w hw
  obtain ⟨z,ho,hd,ht,_⟩ := hp K (data K w)
  exact ⟨ho.trans (congrArg (output K) (degree_unique hd (spec K w hw))),ht⟩

#print axioms same_program
end SignedCancellation

end

noncomputable section
namespace Probe
open Cost Cost.Trace
variable {K : Type} [Field K]

def listIndices := Prog.tab (.atom .copy) (.atom .snd)

theorem table_time (n : ℕ) :
    (execute listIndices (.nat n : Val K)).events.length = 5 + n * 7 := by
  rw [(exact_run (fun _ => 0) _ _).2.1]
  simp [listIndices, Prog.run, Prog.table, Op.steps, Op.apply, Val.asN]

def clear := Prog.loop (.atom .copy) (.atom .zeroN) (.atom .zeroN)

theorem loop_time (n : ℕ) :
    (execute clear (.nat n : Val K)).events.length = 6 + n * 9 := by
  rw [(exact_run (fun _ => 0) _ _).2.1]
  simp only [clear,Prog.run,Op.steps,Op.apply,Val.asN]
  have aux (x : Val K) (q : Result K) (h : q.time = 1) (i : ℕ) :
      (Prog.count q ⟨.nat 0,1,nb 0⟩ (fun _ => ⟨.nat 0,1,nb 0⟩) x i).time = 6 + i * 9 := by
    induction i with
    | zero => simp [Prog.count,h]
    | succ i ih =>
      simp only [Prog.count,ih]
      omega
  exact aux _ _ rfl _

theorem branch (n : ℕ) :
    (execute (.cond (.atom .zeroN) listIndices (.atom .oneN)) (.nat n : Val K)).events.length = 3 := by
  rfl

theorem zero_inverse :
    (execute (.atom .invK) (.fld 0 : Val K)).events.map Event.action =
    [.op .isZero,.branch,.op .zeroK] := by
  simp [execute,atom,pre,act,Val.asK]

theorem invalid_index :
    (execute (.atom .get) (.pair (.vec 0 (fun _ => .nat 0)) (.nat 0) : Val K)).events.map Event.action =
    [.op .fst,.op .snd,.op .length,.test,.branch,.op .zeroN] := by
  simp [execute,atom,pre,act,Val.fst,Val.snd,Val.length,Val.asN]
end Probe

end

#print axioms Probe.table_time
#print axioms Probe.loop_time
#print axioms Probe.zero_inverse
#print axioms Probe.invalid_index
#print axioms Probe.branch

/-!
The formal determinant can be nonzero even if its evaluation at every
point of the input field vanishes. This check uses just one variable.
-/
noncomputable section
namespace FiniteCancellation
open WScaling WScaling.Polynomial Cost Cost.Trace RCost MvPolynomial

abbrev k := ZMod 2

def constant : Square 2 k :=
  Matrix.of fun p q => if p = 1 ∧ q = 1 then 1 else 0

def linear (a : k) : Fin 1 → Square 2 k :=
  fun _ => Matrix.of fun p q => if p = q then a else 0

def data (a : k) : Raw 2 k where
  n := 1
  m := 2
  C := constant
  A := linear a
  w := 0
  rk := fun _ => Matrix.rank_le_width _

theorem direct (a : k) :
    (weightedPencil constant (linear a) 0).det =
      AddMonoidAlgebra.single 0 ((X (0 : Fin 1) * C a) * (1 + X 0 * C a)) := by
  rw [Matrix.det_fin_two]
  simp only [weightedPencil, constant, linear, Matrix.of_apply, Fin.sum_univ_one,
    zero_ne_one, one_ne_zero, false_and, and_false, and_self, if_false, if_true,
    map_zero, map_one, mul_zero, AddMonoidAlgebra.single_zero, zero_add,
    Pi.zero_apply, sub_zero]
  rw [← AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_mul_single, zero_add]

theorem vanish (a : k) (v : Fin 1 → k) :
    eval v ((weightedPencil constant (linear a) 0).det 0) = 0 := by
  have hz : ∀ x : ZMod 2, x * (1+x) = 0 := by decide
  rw [direct, AddMonoidAlgebra.single_apply, if_pos rfl, map_mul, map_add, map_one,
      map_mul, eval_X, eval_C, hz]

theorem formalDegree (a : k) :
    Degree (weightedPencil constant (linear a) 0).det (if a = 0 then none else some 0) := by
  rw [direct]
  by_cases h : a = 0
  · rw [if_pos h, Degree, h, map_zero, mul_zero, zero_mul, AddMonoidAlgebra.single_zero]
  rw [if_neg h, Degree]
  constructor
  · rw [AddMonoidAlgebra.single_apply, if_pos rfl]
    apply mul_ne_zero (mul_ne_zero (X_ne_zero _) (C_ne_zero.mpr h))
    intro hh
    have hz := congrArg (eval (0 : Fin 1 → k)) hh
    simp at hz
  · intro j hj
    rw [AddMonoidAlgebra.single_apply, if_neg (ne_of_lt hj)]

theorem checked :
    ∃ p : Prog, ∀ a : k,
    (execute p (Strong.input (data a))).out = output k (if a = 0 then none else some 0) ∧
    ∀ v : Fin 1 → k, eval v ((weightedPencil constant (linear a) 0).det 0) = 0 := by
  obtain ⟨p,_,_,hp,_⟩ := WeightedEdmonds.strong_degree 2
  refine ⟨p,?_⟩
  intro a
  obtain ⟨z,ho,hd,_⟩ := hp k (data a)
  exact ⟨ho.trans (congrArg (output k) (degree_unique hd (formalDegree a))),vanish a⟩

#print axioms checked
end FiniteCancellation

end
