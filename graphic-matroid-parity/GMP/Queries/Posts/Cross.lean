import GMP.Queries.Posts.Ports

/-!
# Reporting a crossing

Only a row actually returned by the two searches needs its
individual entries computed. The current logical color is read
from the same registry used to translate the exclusion.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev Data := ℕ × (Bit × Bit) × (Bool × Bool)
abbrev Decode (R Y : Type) := Local Y (Request × R) Data

variable {p : Decode R Y} {q : Request} {r : R} {c : ℕ}

def absent : Short.Crossing := ((false,0,0,0,0),false,false)

def emit (d : Data) (color : ℕ) : Short.Crossing :=
  ((true,d.1,color,d.2.1),d.2.2)

def showRow (f : System R Y) (p : Decode R Y) (z : State f × Request × R) :
    Run (State f × Short.Crossing) :=
  Cost.bind ((port f p).run z) fun a =>
  Cost.bind (Registry.probe (a.1,a.2.1)) fun t =>
  ret (a.1,emit a.2 t.2.1)

def inspect (f : System R Y) (p : Decode R Y) (z : Request × State f × Maybe R) :
    Run (State f × Short.Crossing) :=
  branch (ret z.2.2.1) (fun _ => showRow f p (z.2.1,z.1,z.2.2.2))
    (fun _ => ret (z.2.1,absent))

def cross (f : System R Y) (r : R) (p : Decode R Y) (z : State f × Request) :
    Run (State f × Short.Crossing) :=
  Cost.bind (frame (hunt f r) (z.2,z)) (inspect f p)

def seek (f : System R Y) (r : R) (p : Decode R Y) (z : State f × Request) :
    Run (State f × Reply) :=
  let w := cross f r p z
  ((w.1.1,w.1.2.1),w.2)

theorem showRow_checked (f : System R Y) (p : Decode R Y) : Checked Bit (showRow f p) := by
  unfold showRow emit
  certify_cost [(port f p).checked,Registry.probe_expr (S := Full f)]

theorem inspect_checked (f : System R Y) (p : Decode R Y) (e : Scalar Bit R) :
    Checked Bit (inspect f p) := by
  unfold inspect absent
  certify_cost [showRow_checked f p]

theorem cross_checked (f : System R Y) (r : R) (p : Decode R Y) (e : Scalar Bit R) :
    Checked Bit (cross f r p) := by certify_cost [hunt_checked f r e,inspect_checked f p e]

theorem seek_checked (f : System R Y) (r : R) (p : Decode R Y) (e : Scalar Bit R) :
    Checked Bit (seek f r p) := by certify_cost [cross_checked f r p e]

theorem Holds.decode (h : Holds x u s y a φ k) {d : Data} {i : Fin n}
    (ok : Reads p y (q,r) d c) (slot : d.1 = i.val) :
    let w := showRow f p (s,q,r)
    w.1 = (s,emit d (u.tint i).val) ∧ w.2 ≤ c+6 := by
  obtain ⟨same,paid⟩ := h.call ok
  simp only [showRow,Cost.bind,same,slot,h.reg.probe,ret]
  exact ⟨True.intro,by omega⟩

end GMP.Queries.Posts
