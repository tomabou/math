import FastLDMI.Blocking.Pipe.Scalar.BandSetup

/-! Loop over the clipped slabs, and generate the consecutive list of temporary slots. -/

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

def prepareBands (K : Type) [Field K] [DecidableEq K]
    (o : Arms.Dag.Order I) (T : Finset I) (width : ℕ) : ℕ → MM.Result (List (Finset I))
  | 0 => ⟨[],test1+produce 1⟩
  | n+1 =>
    let v := prepareBand K o T width n
    let s := prepareBands K o T width n
    ⟨v.value::s.value,test1+arith1+callWith 4+v.cost+callWith 4+s.cost+push1+produce 1⟩

theorem prepareBands_value (h : DenseRow o) (T : Finset I) (width depth : ℕ) :
    (prepareBands K o T width depth).value = Bank.rows T width depth := by
  induction depth with
  | zero => rfl
  | succ m ih =>
    rw [prepareBands,prepareBand_value h,ih]
    rfl

theorem prepareBands_cost (o : Arms.Dag.Order I) (T : Finset I) (width depth : ℕ) :
    (prepareBands K o T width depth).cost ≤ depth*(90*(o.axis.len+1))+4 := by
  induction depth with
  | zero => simp only [prepareBands];scalar_charges
  | succ m ih =>
    have h := prepareBand_cost (K:=K) o T width m
    simp only [prepareBands,Nat.add_mul,one_mul]
    scalar_charges

def slotWalk (n cap : ℕ) : (m i : ℕ) → i+m ≤ Bank.spare n cap →
    MM.Result (List (Bank.Label n cap))
  | 0,_,_ => ⟨[],test1+produce 1⟩
  | m+1,i,h =>
    let t := slotWalk n cap m (i+1) (by omega)
    ⟨Bank.fresh n cap ⟨i,by omega⟩ :: t.value,
      test1+3*arith1+callWith 4+t.cost+push1+produce 1⟩

theorem slotWalk_value (m i : ℕ) (h : i+m ≤ Bank.spare n cap) :
    (slotWalk n cap m i h).value =
    (List.finRange m).map (fun j => Bank.fresh n cap ⟨i+j.val,by omega⟩) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [slotWalk,List.finRange_succ,List.map_cons,List.map_map,ih,Fin.val_zero,
      Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply,Fin.val_succ]
    congr 2
    omega

theorem slotWalk_cost (m i : ℕ) (h : i+m ≤ Bank.spare n cap) :
    (slotWalk n cap m i h).cost ≤ m*25+4 := by
  induction m generalizing i with
  | zero => simp only [slotWalk];scalar_charges
  | succ m ih =>
    specialize ih (i+1) (by omega)
    simp only [slotWalk]
    scalar_charges

def slotNames (n cap : ℕ) := slotWalk n cap (Bank.spare n cap) 0 (by omega)

theorem slotNames_value (n cap : ℕ) :
    (slotNames n cap).value = Bank.list n cap := by
  simp only [slotNames,slotWalk_value,Bank.list,zero_add,Fin.eta]

theorem slotNames_cost (n cap : ℕ) :
    (slotNames n cap).cost ≤ Bank.size n cap*25+4 := by
  have h := slotWalk_cost (n:=n) (cap:=cap) (Bank.spare n cap) 0 (show 0+Bank.spare n cap ≤ _ by omega)
  unfold slotNames Bank.size Bank.block
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
