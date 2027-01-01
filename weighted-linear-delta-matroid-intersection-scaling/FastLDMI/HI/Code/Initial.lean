import FastLDMI.HI.Code.Loop

/-! # Creating the table and all initial arrays from scalar input reads -/
set_option maxHeartbeats 800000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "J" => Mat (Axes T I) K
local notation "U" => Axes T I

def physicalIndex : Cell z K (@forget T I R) 100 := by
  let x := Cell.input z K W
  let root := (Cell.right z K W T).use (.inL (B := I ⊕ I))
  let ix := Cell.right z K W ((I ⊕ R) ⊕ (I ⊕ R))
  let half := Cell.right z K (W × ((I ⊕ R) ⊕ (I ⊕ R))) (I ⊕ R)
  let i := Cell.right z K ((W × ((I ⊕ R) ⊕ (I ⊕ R))) × (I ⊕ R)) I
  let left := ((i.use (.inL (B := I))).use (.inR (A := T))).use .present
  let right := ((i.use (.inR (A := I))).use (.inR (A := T))).use .present
  let choice := ix.cases (half.cases left (.op .absent)) (half.cases right (.op .absent))
  let out := x.cases (root.use .present) choice
  apply (out.cap (m := 100) (of_decide_eq_true rfl)).cast
  rintro (_|((_|_)|(_|_))) <;> rfl

def loadEntry : Cell z K (fun p : (J × W) × W =>
    initializeTable p.1.1 p.1.2 p.2) 400 := by
  let p := Cell.input z K ((J × W) × W)
  let x := p.fst.snd.seq (physicalIndex z K)
  let y := p.snd.seq (physicalIndex z K)
  let i := Cell.right z K ((J × W) × W) U
  let j := Cell.right z K (((J × W) × W) × U) U
  let arg := (p.fst.fst.first U |>.first U).pair ((i.first U).pair j)
  let body := (y.first U).option (.op .zero) (arg.use .physical)
  apply ((x.option (.op .zero) body).cap (m := 400) (of_decide_eq_true rfl)).cast
  intro a
  simp only [id_eq,initializeTable]
  cases forget a.1.2 <;> cases forget a.2 <;> rfl

def loadTable : Plan z K (fun a : J => initializeTable (R := R) a)
    (fun _ => 1000*N^2) := by
  apply (Plan.vector .vertex (Plan.tab .vertex (loadEntry z K))).cap
  intro x
  have len : z.axis.indices.length = Fintype.card W := z.axis.length_eq
  simp only [visit_const,Lane.axis,axis_len,len,size]
  ring_nf
  omega

def roots : Plan z K (fun _ : J => slots (univ : Finset T) (∅ : Finset I) (∅ : Finset R))
    (fun _ => 100*N) := by
  apply (Plan.mask .vertex ((Cell.right z K J W).seq (rootTag z K))).fit
  · intro x
    ext i
    rcases i with _|((_|_)|(_|_)) <;> simp [slots]
  intro x
  simp only [Lane.axis,axis_len,size]
  omega

def start : Plan z K (fun a : J => z.begin a) (fun _ => 2000*N^2) := by
  let zeros := Plan.tab .vertex (Cell.op (A := J × W) (z := z) (K := K) .zNat)
  let sets := Plan.vector .vertex (empty z K (J × W) .real)
  let ranks := Plan.ordinal z K J .vertex
  let f := (loadTable z K).pair (ranks.pair (zeros.pair sets))
  let m := roots z K
  let id := Plan.tab .vertex (Cell.right z K J W)
  let args := m.pair (m.pair (id.pair id))
  let seen := (empty z K J .reserve).pair ((empty z K J .real).pair args)
  let b := ((f.use .makeFrame).pair seen).use .makeBoard
  let zero := Cell.op (A := J) (z := z) (K := K) .zNat
  let tail := ((Cell.op (A := J) (z := z) (K := K) (.empty (B := LogItem W))).pair
    (zero.pair zero)).plan
  apply ((b.pair tail).use .makeSession).cap
  intro x
  have len : z.axis.indices.length = Fintype.card W := z.axis.length_eq
  simp only [visit_const,Lane.axis,axis_len,len,size,Atom.ticks]
  ring_nf
  omega

end FastLDMI.HI.Code
