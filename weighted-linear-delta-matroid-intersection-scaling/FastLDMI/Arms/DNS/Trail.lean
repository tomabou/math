import FastLDMI.Arms.DNS.Load
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Search trails

A stack entry is an original axis. It is resolved to its current
component by a single name lookup, even after a merge.
-/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}


inductive Trail (G : Gauge V) (C : Cells V) : List V → Prop
  | nil : Trail G C []
  | cons {l x} : x ∈ G.space →
    (∀ y ∈ l, C.name y ≠ C.name x ∧ G.forces y x) → Trail G C l → Trail G C (x :: l)

def touches (C : Cells V) (l : List V) (i : V) := ∃ x ∈ l, C.name x = i

omit [DecidableEq V] in
theorem touches_cons : touches C (x :: l) i ↔ C.name x = i ∨ touches C l i := by
  simp [touches]

namespace Trail
omit [DecidableEq V]

theorem member (t : Trail G C l) (a : x ∈ l) : x ∈ G.space := by
  induction t with
  | nil => contradiction
  | cons u _ _ ih => rcases List.mem_cons.mp a with rfl|e;exact u;exact ih e

theorem head (t : Trail G C (x :: l)) : x ∈ G.space := by cases t;assumption

theorem tail (t : Trail G C (x :: l)) : Trail G C l := by cases t;assumption

theorem before (t : Trail G C (x :: l)) (a : y ∈ l) :
    C.name y ≠ C.name x ∧ G.forces y x := by
  cases t with
  | cons _ g => exact g _ a

theorem clear (t : Trail G C (x :: l)) : ¬ touches C l (C.name x) := by
  rintro ⟨y,a,e⟩; exact (t.before a).1 e

theorem push (t : Trail G C (x :: l)) (p : y ∈ G.space) (q : G.forces x y)
    (a : ¬ touches C (x :: l) (C.name y)) : Trail G C (y :: x :: l) := by
  refine .cons p ?_ t
  intro z b
  refine ⟨fun e => a ⟨z,b,e⟩,?_⟩
  rcases List.mem_cons.mp b with rfl|e
  · exact q
  exact (t.before e).2.trans q

theorem stable (t : Trail G C l) (e : ∀ x ∈ l, F.name x = C.name x) : Trail G F l := by
  induction t with
  | nil => exact .nil
  | @cons r x p u _ ih =>
    refine .cons p ?_ (ih (fun _ q => e _ (List.mem_cons_of_mem _ q)))
    intro y q
    rw [e _ List.mem_cons_self,e _ (List.mem_cons_of_mem _ q)]
    exact u _ q

theorem cross (t : Trail G C (x :: y :: l)) (b : z ∈ y :: l) :
    G.forces z y := by
  rcases List.mem_cons.mp b with rfl|a
  · exact .refl _ _
  exact (t.tail.before a).2

end Trail

structure Search (V : Type) where
  root : Seg V
  cells : Cells V
  slots : V → Status V
  rest : List V
  path : List V

structure Guard (h : V → V) (B : Matrix V V K) (G : Gauge V)
    (A : Search V) (i : V) : Prop where
  sound : Sound h B G (A.cells.cell i) (A.slots i)
  active : onPath (A.slots i) = true ↔ touches A.cells A.path i
  waiting : ∀ P, A.slots i = some ⟨P,false⟩ → ∀ x ∈ A.cells.cell i, x ∈ A.rest

structure Search.Ok (h : V → V) (B : Matrix V V K) (G : Gauge V) (xs : List V)
    (k : ℕ) (A : Search V) : Prop where
  index : Index B xs k G.space A.root
  ground : A.cells.Ground G.space
  members : ∀ i ∈ A.rest, i ∈ G.space
  trail : Trail G A.cells A.path
  guard : ∀ i, A.cells.leader G.space i → Guard h B G A i

variable {A : Search V}
namespace Search.Ok

theorem localize (e : Ok h B G xs k A) (p : i ∈ G.space) :
    Guard h B G A (A.cells.name i) := e.guard _ (e.ground.lead p)

theorem own (e : Ok h B G xs k A) (p : i ∈ G.space) :
    i ∈ A.cells.cell (A.cells.name i) := e.ground.mem.mpr ⟨p,rfl⟩

theorem relay (e : Ok h B G xs k A) (p : i ∈ G.space) (q : j ∈ G.space)
    (f : A.cells.name i = A.cells.name j) : G.forces i j :=
  (e.localize p).sound.together i (e.own p) j (e.ground.mem.mpr ⟨q,f.symm⟩)

theorem entered (e : Ok h B G xs k A) (p : i ∈ A.path) :
    ∃ P, A.slots (A.cells.name i) = some ⟨P,true⟩ := by
  have y := (e.localize (e.trail.member p)).active.mpr ⟨i,p,rfl⟩
  cases b : A.slots (A.cells.name i) with
  | none => simp [b,onPath] at y
  | some u =>
    have q : u.onPath = true := by rw [b] at y;exact y
    exact ⟨u.pin,by rw [← q]⟩

theorem pin (e : Ok h B G xs k A) (p : i ∈ G.space)
    {b : Bool} (q : A.slots (A.cells.name i) = some ⟨P,b⟩) :
    Block h B G (A.cells.cell (A.cells.name i)) P := by
  have r := (e.localize p).sound
  rw [q] at r
  exact r

theorem cycle (e : Ok h B G xs k A) (v : A.path = x :: y :: l)
    (b : i ∈ G.space) (p : G.forces x i)
    (q : A.cells.name i ≠ A.cells.name x)
    (r : touches A.cells A.path (A.cells.name i)) :
    G.coupled (A.cells.cell (A.cells.name x)) (A.cells.cell (A.cells.name y)) := by
  have t := e.trail
  rw [v] at t r
  obtain ⟨z,a,f⟩ := (touches_cons.mp r).resolve_left (Ne.symm q)
  have g := e.relay b (t.tail.member a) f.symm
  exact (e.localize t.head).sound.together.link (e.localize t.tail.head).sound.together
    (e.own t.head) (e.own t.tail.head) ((p.trans g).trans (t.cross a))
    (t.before List.mem_cons_self).2

end Search.Ok

end FastLDMI.Arms.DNS
