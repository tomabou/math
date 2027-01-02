import NR53.SilentBeatCycle
import NR53.LaneState

/-! The test for a passive coordinate uses the earliest old active axis of its part. Both lookups read a permanent handle followed by its current address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {C : I → Config F} {G : I → Bins} {H : I → Agenda}
  {Y₀ : I → Mem Bool} {c : Config F} {g : OrderTree.Log.Book} {α : ℕ}
  {tips : Mem ℕ}

abbrev Badge := (Bool × Mem ℕ) × OrderTree.Log.Book × ℕ

def pastAt (g : OrderTree.Log.Book) (α i : ℕ) :=
  decide (OrderTree.loc g.1.1 (g.2.1 i) < α)

def applies (c : Config F) (v : Badge) (i : ℕ) : Bool :=
  v.1.1 || (if oldAt c.1 i then pastAt v.2.1 v.2.2 i else
    let j := v.1.2 (stageKey c i)
    decide (0 < j) && pastAt v.2.1 v.2.2 (j-1))

def badge (tips : Mem ℕ) (g : OrderTree.Log.Book) (α : ℕ) : Badge := ((false,tips),g,α)

theorem fixed_past {b : X → OrderTree.Log.Book} {u z : X → ℕ}
    (v : Fixed F b) (h : Fixed F u) (p : Fixed F z) :
    Fixed F (fun i => pastAt (b i) (u i) (z i)) :=
  (v.fst.fst.fst.snd.fst.get (v.snd.fst.get p)).lt h

theorem fixed_applies {d : X → Config F} {b : X → Badge} {z : X → ℕ}
    (u : Fixed F d) (v : Fixed F b) (p : Fixed F z) :
    Fixed F (fun i => applies (d i) (b i) (z i)) := by
  have j := v.fst.snd.get (fixed_stageKey u p)
  exact v.fst.fst.either ((fixed_oldAt u.fst p).branch (fixed_past v.snd.fst v.snd.snd p)
    (((Fixed.num 0).lt j).both (fixed_past v.snd.fst v.snd.snd (j.dec (.num 1)))))

end NR53.Reserve.Splice
