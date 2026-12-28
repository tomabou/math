import GMP.Near.Codec.Coupling

/-!
# Scalar enumeration of second-coordinate offers

Each path candidate has 32 signature slots and one small slot.
A point uses at most three slots. Slot flags are tested before
the physical vertex is published.
-/

namespace GMP.Near.Codec

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Visit GMP.Near.Route GMP.Near.Typed
open GMP.Near.Fixed

abbrev Request (k : ℕ) := Frame × Entry k × ℕ
abbrev Output := Bool × Vertex × Bool

def capacity (f : Bool) (k : ℕ) := if f then 3 else choices (arity k)*33

def leafAt (row : Bool) (k : ℕ) (z : Request k) : Output :=
  let x := z.1
  let a := z.2.1
  let i := z.2.2
  let v := foot x a
  if i = 2 then (decide (v.2.1 = 1),fresh v,false) else
  let c := decide (i = 1)
  let enabled := if row then decide (i = 0) else true
  (enabled,(v,label (x,v,a.2.1),if row then false else c),c)

def pathAt (row : Bool) (k : ℕ) (z : Request k) : Output :=
  let x := z.1
  let a := z.2.1
  let i := z.2.2/33
  let j := z.2.2%33
  let p := Visit.pick (arity k) (x,a.1,i)
  let valid := selected (arity k) (x,a.1,p)
  let small := fragile (arity k) (x,a.1.2.1,p)
  if j = 32 then (valid && small,fresh p,false) else
  let z := selector k (x,p,a.2.2)
  let c := combine x p j z
  (valid && !small,(p,j,if row then c else false),c)

def emit (f row : Bool) (k : ℕ) := if f then leafAt row k else pathAt row k

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

def leafFormula (row : Bool) (k : ℕ) : Formula F (leafAt row k) := by
  fixed_formula [labelFormula (F := F)]

def pathFormula (row : Bool) (k : ℕ) : Formula F (pathAt row k) := by
  fixed_formula [pickFormula (F := F) (arity k),selectedFormula (F := F) (arity k),
    fragileFormula (F := F) (arity k),selectorFormula (F := F) k,dotFormula (F := F)]

def emitFormula (f row : Bool) (k : ℕ) : Formula F (emit f row k) := by
  cases f
  · exact pathFormula row k
  exact leafFormula row k

end Syntax

variable {x : Frame} {R K k i j : ℕ} {a b : Entry k} {f d c e : Bool}
    {p q : Code} {u v : Vertex}

theorem leafAt_sound (x : Frame) (a : Entry k) (d : Bool) (i : ℕ) :
    let y := leafAt d k (x,a,i)
    y.1 = true → LeafOffer d x a y.2.1 y.2.2 := by
  simp only [leafAt]
  split
  · exact fun yes => .inr ⟨of_decide_eq_true yes,rfl⟩
  exact fun _ => .inl rfl

theorem pathAt_sound (x : Frame) (a : Entry k) (d : Bool) (i : ℕ) :
    let y := pathAt d k (x,a,i)
    y.1 = true → PathOffer d x a y.2.1 y.2.2 := by
  simp only [pathAt]
  split
  · intro yes
    obtain ⟨ok,sm⟩ := Bool.and_eq_true _ _ |>.mp yes
    exact ⟨_,selected_iff.mp ok,.inr ⟨(fragile_iff ..).mp sm,rfl⟩⟩
  next ne =>
    intro yes
    obtain ⟨ok,sm⟩ := Bool.and_eq_true _ _ |>.mp yes
    have lt := Nat.mod_lt i (by decide : 0 < 33)
    have low : i%33 < 32 := by omega
    refine ⟨_,selected_iff.mp ok,.inl ⟨?_,_,low,rfl,fun _ => rfl⟩⟩
    intro hit
    rw [(fragile_iff ..).mpr hit] at sm
    contradiction

theorem emit_sound (x : Frame) (a : Entry k) (f d : Bool) (i : ℕ) :
    let y := emit f d k (x,a,i)
    y.1 = true → Offer f d x a y.2.1 y.2.2 := by
  cases f
  · exact pathAt_sound x a d i
  exact leafAt_sound x a d i

end GMP.Near.Codec
