import FastLDMI.Arms.Later

/-! # Ordered selections and their two-column transfer -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal Polar

structure Slot (V K : Type) where
  row : V → K
  arm : V → K

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {p : Portal V K}
    {D E : List (Slot V K)}

def turn (D : List (Slot V K)) (x y : V → K) : (V → K) × (V → K) :=
  D.foldr (fun i z => (i.arm,wedge i.row z.1 z.2)) (x,y)

def value (f e : V → K) (D : List (Slot V K)) (x y : V → K) :=
  e ⬝ᵥ wedge f (turn D x y).1 (turn D x y).2

omit [DecidableEq V] in
theorem turn_join (D E : List (Slot V K)) (x y : V → K) :
    turn (D ++ E) x y = turn D (turn E x y).1 (turn E x y).2 := by
  simp [turn]

omit [DecidableEq V] in
theorem turn_snoc (D : List (Slot V K)) (i : Slot V K) (x y : V → K) :
    turn (D ++ [i]) x y = turn D i.arm (wedge i.row x y) :=
  turn_join D [i] x y

inductive Tape (h : V → V) (B : Matrix V V K) :
    List (Site V K) → Finset V → List (Slot V K) → Prop
  | nil : Tape h B [] ∅ []
  | skip {P q D X} : Tape h B P q D → Tape h B (X :: P) q D
  | pick {P q D X t} : Packet h X.zone t → Tape h B P q D →
      Tape h B (X :: P) (t ∪ q) (⟨B X.pivot,echo B t X.normal⟩ :: D)

namespace Tape

theorem path (t : Tape h B P q D) (p : Portal V K)
    (e : (p.process h B P).det x y = (p.process h B P).det a b) :
    p.det (turn D x y).1 (turn D x y).2 =
      p.det (turn D a b).1 (turn D a b).2 := by
  induction t generalizing p with
  | nil => exact e
  | skip _ ih => exact (advance_eq.mp (ih (p.advance _ _ _) e)).1
  | pick j _ ih => exact (advance_eq.mp (ih (p.advance _ _ _) e)).2 _ j

theorem covers (m : March h B s P t) (l : q ⊆ s \ t) (w : Whole h q) :
    ∃ D, Tape h B P q D := by
  induction m generalizing q with
  | nil =>
    simp at l
    subst q;exact ⟨_,.nil⟩
  | @cons s X u P t v e n r ih =>
    subst s
    have z : q \ X.zone ⊆ u \ t := by
      intro i y
      obtain ⟨a,b⟩ := mem_sdiff.mp y
      obtain ⟨m,j⟩ := mem_sdiff.mp (l a)
      exact mem_sdiff.mpr ⟨(mem_union.mp m).resolve_left b,j⟩
    obtain ⟨D,g⟩ := ih z (w.diff v.whole)
    have d : q ∩ X.zone ∪ q \ X.zone = q := by rw [union_comm,sdiff_union_inter]
    by_cases k : (q ∩ X.zone).Nonempty
    · have j := Tape.pick (X := X) ⟨inter_subset_right,w.meet v.whole,k⟩ g
      rw [d] at j;exact ⟨_,j⟩
    rw [not_nonempty_iff_eq_empty.mp k,empty_union] at d
    rw [d] at g; exact ⟨_,.skip g⟩

end Tape
end FastLDMI.Arms
