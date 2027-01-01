import FastLDMI.Blocking.Pipe.Scalar.SourceLoop

/-! Charge the stable event filter and the missing-child expansion. -/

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

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
open Control
variable {v m₀ : Bk} {r : Rp} {z : Pair} {j : Pick} {d₀ : PathLog I X K}
    {fl : FlatLog I X K} {job : DuelLog I X K} {p₀ : Pk} {s : Si} {g₀ : Fd}
def readBits : List (StageEvent I P Q R) → MM.Result (List Bool)
  | [] => ⟨[],test1+produce 1⟩
  | .receive .. :: xs =>
    let t := readBits xs
    ⟨t.value,test1+fields 2+test1+callWith 1+t.cost+produce 1⟩
  | .send _ e :: xs =>
    let t := readBits xs
    ⟨e.message.isSome::t.value,test1+fields 2+readNode 2+fetch1+test1+
      callWith 1+t.cost+push1+produce 1⟩

theorem readBits_value (xs : List (StageEvent I P Q R)) :
    (readBits xs).value = xs.filterMap present := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [readBits,ih,List.filterMap_cons,present]

theorem readBits_cost (xs : List (StageEvent I P Q R)) :
    (readBits xs).cost ≤ xs.length*25+4 := by
  induction xs with
  | nil => simp only [readBits];scalar_charges
  | cons x xs ih => cases x <;> simp only [readBits,List.length_cons] <;> scalar_charges

def fillLoop : List Bool → List Rp → MM.Result (List Rp)
  | [],_ => ⟨[],test1+produce 1⟩
  | true::_,[] => ⟨[],test1+fields 2+2*test1+produce 1⟩
  | true::xs,r::rs =>
    let t := fillLoop xs rs
    ⟨r::t.value,test1+fields 2+test1+readNode 2+callWith 2+t.cost+push1+produce 1⟩
  | false::xs,rs =>
    let t := fillLoop xs rs
    ⟨.loss ∅::t.value,test1+fields 2+test1+fetch1+formNode 1+callWith 2+t.cost+push1+produce 1⟩

theorem fillLoop_value (bs : List Bool) (rs : List Rp) :
    (fillLoop bs rs).value = fill bs rs := by
  induction bs generalizing rs with
  | nil => rfl
  | cons b bs ih => cases b <;> cases rs <;> simp only [fillLoop,fill,ih]

theorem fillLoop_cost (bs : List Bool) (rs : List Rp) :
    (fillLoop bs rs).cost ≤ bs.length*25+4 := by
  induction bs generalizing rs with
  | nil => simp only [fillLoop];scalar_charges
  | cons b bs ih =>
    have h := ih rs
    cases b with
    | false => simp only [fillLoop,List.length_cons];scalar_charges
    | true =>
      cases rs with
      | nil => simp only [fillLoop,List.length_cons];scalar_charges
      | cons _ rs =>
        have k := ih rs
        simp only [fillLoop,List.length_cons];scalar_charges

def restoreMissing (es : List (StageEvent I P Q R)) (rs : List Rp) :=
  let t := readBits es
  let u := fillLoop t.value rs
  MM.Result.mk u.value (callWith 1+t.cost+callWith 2+u.cost+produce 1)

theorem restoreMissing_value (es : List (StageEvent I P Q R)) (rs : List Rp) :
    (restoreMissing es rs).value = fill (es.filterMap present) rs := by
  simp only [restoreMissing,readBits_value,fillLoop_value]

theorem restoreMissing_cost (es : List (StageEvent I P Q R)) (rs : List Rp) :
    (restoreMissing es rs).cost ≤ es.length*50+30 := by
  have k := readBits_cost es
  have s := List.length_filterMap_le present es
  have u := fillLoop_cost (readBits es).value rs
  have b : (readBits es).value.length ≤ es.length := by rw [readBits_value];exact s
  simp only [restoreMissing]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
