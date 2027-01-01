import FastLDMI.Numeric.Entry.Code.Blocks
import FastLDMI.Numeric.Entry.Refinement

/-!
# Materializing one cell of the expanded branch matrix
-/

open Sum LDMI

namespace FastLDMI.Numeric.Entry.Code.Carry

open Expr

variable {K : Type} [Field K] {m i : ℕ}

abbrev Input (m i : ℕ) (K : Type) :=
  Canopy (Fin m) (Fin i) K × (Fin i → Bool) × (Fin i → ℤ)

abbrev V (m : ℕ) := Fin m ⊕ Fin m
abbrev U (m i : ℕ) := Axes (Fin m) (Fin i)
abbrev X (m i : ℕ) := Axes (V m) (Fin i)
abbrev Z (m i : ℕ) := Packed (V m) (Fin i)
abbrev Q (m i : ℕ) := Cone.Slot (Fin m) (Fin i ⊕ Fin i)

def canopy (m i : ℕ) : Expr K (fun x : Input m i K => x.1) := .atom .left

def support (x : Input m i K) := Scaling.support x.2.1

def route (m i : ℕ) :
    Expr K (Canopy.route (V:=Fin m) (I:=Fin i)) := by
  refine .correct
    (dispatch (here _) (dispatch (here _) (inL (.atom .l)) (.atom .r)) (inL (.atom .r))) ?_
  rintro ((_|_)|_) <;> rfl

def key (m i : ℕ) : Key (X m i) := .sum (.sum (.ix m) (.ix m)) (.sum (.ix i) (.ix i))

def row (m i : ℕ) :
    Expr K (fun x : (Input m i K × Fin m) × U m i => Cone.row x.1.1.1.coeff x.1.2 x.2) := by
  let u := here (K:=K) ((Input m i K × Fin m) × U m i)
  let a := u.l.l.l.seq (.atom .coeff)
  let eq := u.r.eq u.l.r.inL (indices m i)
  refine .correct (sub (.branch eq (.one _) (.zero _)) (a.lookup u.l.r u.r)) ?_
  intro
  simp [Cone.row]

def entries (m i : ℕ) :
    Scalar (fun x : Input m i K => Cone.matrix x.1.contact x.1.coeff) := by
  let p := here (K:=K) ((Input m i K × Q m i) × Q m i)
  let hl := here (K:=K) ((((Input m i K × Q m i) × Q m i) × U m i) × Fin m)
  let c := Scalar.read (M:=fun x : Input m i K => x.1.contact)
    ((canopy m i).seq (.atom .contact))
  let flip := ((hl.l.l.l.l.pair hl.r).pair hl.l.r).seq (row m i)
  refine .correct (.either p.l.r
    (.either (p.r.useLeft _) ((Scalar.arguments ..).seq c) (flip.seq (.atom .neg)))
    (.either (p.r.useLeft _) ((Scalar.arguments ..).seq (row m i)) (.zero _))) ?_
  rintro ⟨⟨x,u|u⟩,v|v⟩ <;> rfl

def expanded (m i : ℕ) : Scalar (fun x : Input m i K => x.1.expanded) :=
  Scalar.change (r:=Canopy.route) (entries m i) (route m i)

def full (m i : ℕ) : Scalar (fun x : Input m i K =>
    blocks (Reduction.Padding.attach x.1.expanded) (Entry.unitPair (Fin i) K)) :=
  Scalar.block (Scalar.attach (key m i) (expanded m i)) (Scalar.unitPair _ i)

/-- An old leaf is reached through the reserved mandatory slot just
when the corresponding bit of the previous solution is set. -/
def locate (m i : ℕ) :
    Column K (fun x : Input m i K => Entry.locate (T:=V m) (support x)) := by
  let p := here (K:=K) (Input m i K × Z m i)
  let before := here (K:=K) ((Input m i K × Z m i) × X m i)
  let inside := before.r
  let slot := here (K:=K)
    (((Input m i K × Z m i) × X m i) × (Fin i ⊕ Fin i))
  let optional := here (K:=K) ((Input m i K × Z m i) × (Fin i ⊕ Fin i))
  let dest := here (K:=K) (((Input m i K × Z m i) × (Fin i ⊕ Fin i)) × Fin i)
  let idx := here (K:=K)
    ((((Input m i K × Z m i) × X m i) × (Fin i ⊕ Fin i)) × Fin i)
  let left := idx.l.l.l.l.r.l.get idx.r
  let right := dest.l.l.l.r.l.get dest.r
  refine .correct (.either p.r
    (.either inside (inL (inL (inL (here _).r)))
      (.either slot.r
        (.branch left (inL (inL (inR idx.r.inL))) (inR idx.r.inL))
        (.branch left (inL (inL (inR idx.r.inR))) (inR idx.r.inR))))
    (.either optional.r
      (.branch right (inL (inR (inR dest.r.inL))) (inL (inL (inR dest.r.inL))))
      (.branch right (inL (inR (inR dest.r.inR))) (inL (inL (inR dest.r.inR)))))) ?_
  rintro ⟨x,(u|(u|u))|(u|u)⟩ <;> simp [Entry.locate,support]

def oriented (m i : ℕ) :
    Scalar (fun x : Input m i K => orient x.1.expanded (support x)) :=
  Scalar.map (r:=fun x => Entry.locate (support x)) (full m i) (locate m i)

end FastLDMI.Numeric.Entry.Code.Carry
