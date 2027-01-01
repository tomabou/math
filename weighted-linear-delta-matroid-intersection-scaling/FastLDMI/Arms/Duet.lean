import FastLDMI.Arms.Project

/-! # The two live rows; linearity in each chosen column -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {p : Portal V K}
    {D E : List (Slot V K)}

section
omit [DecidableEq V]

theorem value_join (f g : V → K) (D E : List (Slot V K)) (x y : V → K) :
    value f g (D ++ E) x y = value f g D (turn E x y).1 (turn E x y).2 := by
  rw [value,turn_join];rfl

theorem value_snoc (f g : V → K) (D : List (Slot V K)) (i : Slot V K) (x y : V → K) :
    value f g (D ++ [i]) x y = value f g D i.arm (wedge i.row x y) :=
  value_join f g D [i] x y

def answer (f g x : V → K) := (f ⬝ᵥ x) • g - (g ⬝ᵥ x) • f

theorem value_cons (f g : V → K) (i : Slot V K) (D : List (Slot V K)) (x y : V → K) :
    value f g (i :: D) x y = value i.row (answer f g i.arm) D x y :=
  wedge_right _ _ _ _

def duet (f g : V → K) (D : List (Slot V K)) :=
  D.foldl (fun r i => (i.row,answer r.1 r.2 i.arm)) (f,g)

theorem duet_value (f g : V → K) (D : List (Slot V K)) (x y : V → K) :
    value f g D x y = (duet f g D).2 ⬝ᵥ wedge (duet f g D).1 x y := by
  induction D generalizing f g with
  | nil => rfl
  | cons i D ih => exact (value_cons _ _ _ _ _ _).trans (ih _ _)

theorem value_left (f g : V → K) (D : List (Slot V K)) (y : V → K) :
    ∃ r, ∀ x, value f g D x y = r ⬝ᵥ x := by
  refine ⟨_,fun x => (duet_value _ _ _ _ _).trans (wedge_left _ _ _ _)⟩

theorem value_right (f g : V → K) (D : List (Slot V K)) (x : V → K) :
    ∃ r, ∀ y, value f g D x y = r ⬝ᵥ y := by
  refine ⟨_,fun y => (duet_value _ _ _ _ _).trans (wedge_right _ _ _ _)⟩

theorem value_splice (f g : V → K) (D E : List (Slot V K)) (a x y : V → K) :
    ∃ r, ∀ z, value f g (D ++ ⟨a,z⟩ :: E) x y = r ⬝ᵥ z := by
  obtain ⟨r,e⟩ := value_left f g D (wedge a (turn E x y).1 (turn E x y).2)
  exact ⟨r,fun z => (value_join _ _ _ _ _ _).trans (e z)⟩

end

theorem Wall.open_echo
    (w : Wall ((start f g).process h B P) [X]) (a : X.Active h B)
    (d : Tape h B P q D) (m : March h B s P t) (sub : X.zone ⊆ t)
    (k : Clean h B s) (j : Packet h X.zone u) :
    KernelTest B (q ∪ u) f g ↔ value f g D X.base (echo B u X.normal) ≠ 0 := by
  have z := j.broken (k.restrict (sub.trans m.sub) a.whole)
  obtain ⟨x,y,l⟩ := z.twin
  obtain ⟨r,e⟩ := value_right f g D X.base
  rw [w.open_last a d m sub k j l,e,e]
  exact (l.rep X.normal).equiv (z.signal _) _

end FastLDMI.Arms
