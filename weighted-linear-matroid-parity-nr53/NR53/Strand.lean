import NR53.Tape
import UMP.HIEntry

/-! A path is stored by its root and its ordered real endpoints.
The length of an unprojected path never enters the code. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} {c : Config V} {s : UMP.HI.State V F}
  {x y z : V} {d : Step2 V} {p q : List V}

abbrev Strand := ℕ × Ids

def strand (e : V → ℕ) (c : Config V) (p : List V) : Strand :=
  ((p.head?.map e).getD 0,Tape.raw e (p.filter c.real))

def joinEnd (t : Strand) (i j : ℕ) : Strand :=
  (t.1,Tape.push (Tape.push t.2 i) j)

def bend (other arm prev : Strand) : Strand :=
  (other.1,Tape.glue (other.2,arm.2,prev.2.1))

theorem strand_length (e : V → ℕ) (c : Config V) (p : List V) :
    (strand e c p).2.1 = Path.mass c.real p := rfl

theorem strand_grow (e : V → ℕ) (h : p ≠ []) (u : c.real x = true) (v : c.real y = true) :
    strand e c (p ++ [x,y]) = joinEnd (strand e c p) (e x) (e y) := by
  cases p with
  | nil => contradiction
  | cons a t =>
    unfold joinEnd strand
    dsimp only
    rw [Tape.push_raw,Tape.push_raw,List.filter_append]
    simp [u,v]

theorem strand_splice (e : V → ℕ) (h : p ≠ []) (u : c.real x = false) (v : c.real y = false)
    (q : List V) :
    strand e c (Path.splice p x y q) = strand e c (p ++ q) := by
  unfold strand Path.splice
  rw [List.filter_append,List.filter_append,List.filter_append]
  cases p <;> simp_all

theorem strand_tip (e : V → ℕ) (h : p ≠ []) (u : c.real x = false) (v : c.real y = false) :
    strand e c (p ++ [x,y]) = strand e c p := by
  simpa [Path.splice] using strand_splice e h u v []

variable [DecidableEq V]

end NR53.Ordinary.HI
