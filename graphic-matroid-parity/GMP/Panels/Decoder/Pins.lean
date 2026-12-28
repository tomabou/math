import GMP.Panels.Decoder.SweepBits

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Stroke

open GMP.Tour
variable (S : Stroke p)


/-- A representative of the current active tree vertex is determined
by all the retained cuts. -/
def Shows (v : Fin (p+1)) (f : Fin p → Prop) :=
  Active S.tree v ∧ ∀ i, S.atlas v i = if f i then 1 else 0

def Location (v : Fin (p+1)) (h : ℕ) := S.Shows v (fun i => S.inside i h)

structure Pins (S : Stroke p) where
  origin : Fin p → Fin (p+1)
  dest : Fin p → Fin (p+1)
  start : ∀ i, S.Location (origin i) (S.lo i)
  stop : ∀ i, S.Location (dest i) (S.hi i)

namespace Pins

variable {S} (B : Pins S)

def forest : Graph (p+1) p := fun i => if S.tree i then (i.succ,B.origin i) else (0,0)

def extra : Graph (p+1) p := fun i => if S.tree i then (0,0) else (B.origin i,B.dest i)

theorem parent_lt (on : S.tree y = true) (eq : B.origin x = y.succ) :
    S.lo y < S.lo x := by
  have read := (B.start x).2 y
  rw [eq,S.vertex,S.bit_one on] at read
  split at read
  · next yes => exact yes.2.1
  exact (one_ne_zero read).elim

theorem ancestry (d : Fin (p+1) → Bit) (flat : ∀ i, grad B.forest d i = 0)
    (i : Fin p) (on : S.tree i = true) : d i.succ = d 0 := by
  have link := flat i
  simp only [grad,forest,on,ite_true,add_zero_iff] at link
  rw [link]
  rcases (B.start i).1 with root|⟨j,t,eq⟩
  · rw [root]
  rw [eq]
  exact ancestry d flat j t
termination_by S.lo i
decreasing_by exact B.parent_lt t eq

theorem unit (i j : Fin p) :
    grad B.forest (fun v => S.atlas v i) j = if S.tree j then one i j else 0 := by
  cases h : S.tree j
  · simp [grad,forest,h]
  simp only [grad,forest,h,ite_true,S.vertex,(B.start j).2]
  by_cases eq : i=j
  · subst i
    simp [one,S.bit_one h,S.self_left]
  simp [bit,S.common h (Ne.symm eq),one,eq,add_same_zero]

end Pins

end Stroke

end GMP.Panels.Decoder
