import FastLDMI.Blocking.Pipe.Scalar.Prepped

/-! Materialize the clipped ordinary slabs from an indexed row order. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

def DenseRow (o : Arms.Dag.Order I) := ∀ i, o.key i = (Bank.rank i).val

def numericOrder (n : ℕ) : Arms.Dag.Order (Fin n) :=
  ⟨.fin _ ⟨0,0,0,0⟩,Fin.val,fun _ _ e => e⟩

theorem numericOrder_dense (n : ℕ) : DenseRow (numericOrder n) := by
  let f : Fin n → Fin n := fun i => Fin.cast (Fintype.card_fin n) (Bank.rank i)
  have s : StrictMono f := fun _ _ e => Bank.rank_strict e
  exact fun i => congrArg Fin.val (congrFun (le_antisymm s.id_le s.le_id) i)

def bucket (o : Arms.Dag.Order I) (T : Finset I) (lo hi : ℕ) (Z : Finset I) :
    List I → MM.Result (Finset I)
  | [] => ⟨Z,test1+produce 1⟩
  | i::xs =>
    let t := bucket o T lo hi Z xs
    let c := readNode 2+callWith 6+t.cost+2*fetch1+2*arith1+2*arith1+test1+produce 1
    if o.key i < hi ∧ lo ≤ o.key i ∧ i ∈ T then ⟨insert i t.value,c+store1⟩
    else ⟨t.value,c⟩

theorem bucket_value (h : DenseRow o) (T : Finset I) (width depth : ℕ) (xs : List I) :
    (bucket o T (width*depth) (width*(depth+1)) ∅ xs).value =
    xs.toFinset ∩ (Bank.slab I width depth ∩ T) := by
  induction xs with
  | nil => simp [bucket]
  | cons i xs ih =>
    rw [bucket,List.toFinset_cons,h i]
    split <;> ext j <;> simp only [ih,mem_insert,mem_inter,Bank.in_slab] <;> grind

theorem bucket_cost (o : Arms.Dag.Order I) (T : Finset I) (lo hi : ℕ) (Z : Finset I)
    (xs : List I) : (bucket o T lo hi Z xs).cost ≤ xs.length*35+4 := by
  induction xs with
  | nil => simp only [bucket];scalar_charges
  | cons i xs ih =>
    simp only [bucket,List.length_cons]
    split <;> scalar_charges

def prepareBand (K : Type) [Field K] [DecidableEq K]
    (o : Arms.Dag.Order I) (T : Finset I) (width depth : ℕ) :=
  let z := invoke (clearCode K o.axis) ()
  let t := bucket o T (width*depth) (width*(depth+1)) z.value o.axis.indices
  MM.Result.mk t.value (callWith 1+z.cost+3*arith1+callWith 6+t.cost+produce 1)

theorem prepareBand_value (h : DenseRow o) (T : Finset I) (width depth : ℕ) :
    (prepareBand K o T width depth).value = Bank.slab I width depth ∩ T := by
  simp only [prepareBand,invoke_value,bucket_value h]
  exact inter_eq_right.mpr fun i _ => List.mem_toFinset.mpr (o.axis.contains i)

theorem prepareBand_cost (o : Arms.Dag.Order I) (T : Finset I) (width depth : ℕ) :
    (prepareBand K o T width depth).cost ≤ 50*(o.axis.len+1) := by
  have b := invoke_time (clearCode K o.axis) ()
  have k := bucket_cost o T (width*depth) (width*(depth+1))
    (invoke (clearCode K o.axis) ()).value o.axis.indices
  simp only [prepareBand,Axis.len] at *
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
