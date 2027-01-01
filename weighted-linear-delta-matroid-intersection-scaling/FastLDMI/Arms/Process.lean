import FastLDMI.Arms.Advance

/-! # Coefficient tests for all choices inside a formal prefix -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Portal

noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {f g : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {p : Portal V K}
    {x y v w : V → K}

theorem advance_zero :
    (p.advance h B X).det x y = 0 ↔ p.det x y = 0 ∧
      ∀ t, Packet h X.zone t →
        p.det (echo B t X.normal) (wedge (B X.pivot) x y) = 0 := by
  rw [advance_det]
  exact (pencil_zero _ _ _).trans (by simp)

theorem advance_eq :
    (p.advance h B X).det x y = (p.advance h B X).det v w ↔
      p.det x y = p.det v w ∧
      ∀ t, Packet h X.zone t →
        p.det (echo B t X.normal) (wedge (B X.pivot) x y) =
        p.det (echo B t X.normal) (wedge (B X.pivot) v w) := by
  rw [advance_det,advance_det,← sub_eq_zero,pencil_diff,pencil_zero]
  simp only [sub_eq_zero,mem_packets]

theorem advance_F_zero :
    (p.advance h B X).F x = 0 ↔ p.F x = 0 ∧
      ∀ t, Packet h X.zone t →
        p.F (echo B t X.normal) = 0 ∨ B X.pivot ⬝ᵥ x = 0 := by
  rw [advance_F]
  refine (pencil_zero _ _ _).trans ?_
  simp only [mem_packets,mul_eq_zero,map_eq_zero]

def process (p : Portal V K) (h : V → V) (B : Matrix V V K) (L : List (Site V K)) :=
  L.foldl (fun q X => q.advance h B X) p

theorem process_join (p : Portal V K) (h : V → V) (B : Matrix V V K)
    (L M : List (Site V K)) :
    p.process h B (L ++ M) = (p.process h B L).process h B M :=
  List.foldl_append

theorem process_snoc (p : Portal V K) (h : V → V) (B : Matrix V V K)
    (L : List (Site V K)) (X : Site V K) :
    p.process h B (L ++ [X]) = (p.process h B L).advance h B X :=
  process_join p h B L [X]

theorem before_F (m : (p.process h B L).F x = 0) : p.F x = 0 := by
  induction L generalizing p with
  | nil => exact m
  | cons _ _ ih => exact (advance_F_zero.mp (ih (p := p.advance _ _ _) m)).1

theorem before_det (m : (p.process h B L).det x y = 0) : p.det x y = 0 := by
  induction L generalizing p with
  | nil => exact m
  | cons _ _ ih => exact (advance_zero.mp (ih (p := p.advance _ _ _) m)).1

end
end FastLDMI.Arms.Portal
