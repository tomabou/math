import NR53.ArchiveScalarCost

/-! Reconstruct an individual record with a constant number of arithmetic operations after looking up the correction pair. At the last slot no search is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable {d : Deltas F} {q : Times} {g : Pile F} {z : Mem (Data F)} {a : F}

def assemble (w : Foot F) (i j : ℕ) (q : Times) (k : ℕ) (p : F × F) : Slot F :=
  (saved w.1 q k,j,p.1,(q.2 k).2,increase w.2 i j (added w.1 q k) p.2)

variable [DecidableEq F]
variable {A : X → Foot F} {I₀ J K : X → ℕ} {Q : X → Times} {D : X → Deltas F}

theorem fixed_load {u : X → Slot F} {v : X → Mem (Data F)}
    (h : Fixed F v) (a : Fixed F u) :
    Fixed F (fun x => load (v x) (u x)) :=
  a.fst.pair (a.snd.fst.pair (a.snd.snd.fst.pair ((h.get a.snd.snd.snd.fst).pair
    a.snd.snd.snd.snd)))

end NR53.Front.Archive
