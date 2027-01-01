import FastLDMI.HI.Code.Masks

/-! # Domain membership, ownership and parent priority -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "D" => Board T I R K
local notation "N" => size T I R

def inUse :
    Cell z K (fun p : D × (I ⊕ R) => p.2 ∈ p.1.seen.disjSum p.1.used) 60 := by
  let b := Cell.left z K D (I ⊕ R)
  let k := Cell.right z K D (I ⊕ R)
  let i := Cell.right z K (D × (I ⊕ R)) I
  let j := Cell.right z K (D × (I ⊕ R)) R
  let old := ((b.first I).use .seen).has i .real
  let aux := ((b.first R).use .used).has j .reserve
  apply ((k.cases old aux).cap (m := 60) (of_decide_eq_true rfl)).cast
  rintro ⟨b,i|j⟩ <;> simp

def known :
    Cell z K (fun p : D × W => p.2 ∈ p.1.known) 250 := by
  let b := Cell.left z K D W
  let i := Cell.right z K D W
  let tag := Cell.right z K (D × W) ((I ⊕ R) ⊕ (I ⊕ R))
  let j := Cell.right z K ((D × W) × ((I ⊕ R) ⊕ (I ⊕ R))) (I ⊕ R)
  let key := ((b.first ((I ⊕ R) ⊕ (I ⊕ R))).first (I ⊕ R)).pair j
  let check := key.seq (inUse z K)
  let both := tag.cases check check
  apply ((i.cases (.op .truth) both).cap (m := 250) (of_decide_eq_true rfl)).cast
  rintro ⟨b,t|(u|v)⟩ <;> simp [Board.known,slots]

def block : Plan z K (fun p : D × W => p.1.block p.2) (fun _ => 400*N) := by
  let a := Cell.left z K (D × W) W
  let i := Cell.right z K (D × W) W
  let m := (a.fst.pair i).seq (known z K)
  let p := m.and ((a.fst.owner i).eqV a.snd)
  apply (Plan.mask .vertex (p.cap (m := 350) (of_decide_eq_true rfl))).fit
  · intro x; ext; simp
  intro x
  simp only [Lane.axis,axis_len,size]
  omega

def span : Plan z K (fun p : D × Finset W => p.1.span p.2) (fun _ => 400*N) := by
  let a := Cell.left z K (D × Finset W) W
  let i := Cell.right z K (D × Finset W) W
  let m := (a.fst.pair i).seq (known z K)
  let p := m.and (a.snd.hasV (a.fst.owner i))
  apply (Plan.mask .vertex (p.cap (m := 350) (of_decide_eq_true rfl))).fit
  · intro x; ext; simp
  intro x
  simp only [Lane.axis,axis_len,size]
  omega

def priority : Cell z K (fun p : D × W => p.1.priority p.2) 500 := by
  let b := Cell.left z K D W
  let i := Cell.right z K D W
  let e := b.owner i
  let m := (b.pair e).seq (known z K)
  let p := m.and (b.assigned e).not
  let high := (b.rank (b.parent e)).binary (.op .oneNat) .plus
  apply ((p.branch high (.op .zNat)).cap (m := 500) (of_decide_eq_true rfl)).cast
  intro x
  simp [Board.priority,Board.height]

def firstStep :
    Plan z K (fun p : D × Finset W × W => p.1.firstStep z.axis p.2.1 p.2.2)
      (fun _ => 100*N) := by
  let a := Cell.left z K (D × Finset W × W) W
  let i := Cell.right z K (D × Finset W × W) W
  let p := (a.snd.fst.hasV i).and ((a.fst.parent i).eqV a.snd.snd)
  let ret := p.branch (i.use .present) (.op .absent)
  apply ((Plan.axis z K (D × Finset W × W) .vertex).seek ret).cap
  intro x
  simp only [Lane.axis,axis_count,Atom.ticks,size]
  omega

end FastLDMI.HI.Code
