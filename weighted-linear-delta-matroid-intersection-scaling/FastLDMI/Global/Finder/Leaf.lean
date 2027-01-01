import FastLDMI.Global.Finder.Physical

/-! # Masked physical leaf initialization -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
variable {P : Input V K} {L M A : Matrix V V K}
    {k : U} {h : V} {q : V → ℤ} {e : U → V} {c : V → Prop}
    {φ : V → K} {l : ℤ} {x : Bed V K}
    {z : Twig V K} {u : Record U K} {a : U → Prop} {D : Finset U}


def idle (D : Finset U) : Bool := decide (D ≠ univ ∨ Fintype.card U = 1)
def leaf (K : Type) [Field K] (k : U) (D : Finset U) := seed K k (idle D)
theorem leaf_board (K : Type) [Field K] (k : U) (D : Finset U) :
    Board k (leaf K k D) := seed_board ..

section
variable (s : Span c e) (m : e k = h) (t : Alt P.mat) (v : Honest P)
include s m t v

theorem paired (p : Arbor.Pair P c h q L M A) :
    (leaf_board K k D).exact (P.tile e q L) (· ⊆ D) := by
  have f := embedded t v (p.face t) s m
  obtain ⟨w,r⟩ := s.fill _ p.partner
  have full (d : Finset U) (b : (P.tile e q L).legal d) (n : d ≠ ∅) :
      d = univ := ((p.legal s m r d).mp b).resolve_left n
  by_cases y : D = univ
  · have z : idle D = false := by simp [idle,y,p.size s m r]
    unfold leaf_board leaf; rw [z]
    refine f.two (empty_subset _) (by rw [y]) full ?_
    intro i n j
    rw [(p.cases s m r i).resolve_left n]; exact (p.cases s m r j).symm
  have z : idle D = true := by simp [idle,y]
  unfold leaf_board leaf; rw [z]
  refine f.blank_exact (W := (· ⊆ D)) (empty_subset _) ?_
  intro d b h
  by_contra n
  exact y (eq_univ_of_forall fun i => b (by rw [full d h n]; exact mem_univ _))

theorem terminal (p : OrdinaryPoint P c h L) :
    (leaf_board K k D).exact (P.tile e q L) (· ⊆ D) := by
  have f := embedded t v (p.face t q) s m
  have size : Fintype.card U = 1 := Fintype.card_eq_one_iff.mpr ⟨k,fun i => p.eq s i k⟩
  have z : idle D = true := by simp [idle,size]
  unfold leaf_board leaf; rw [z]
  refine f.blank_exact (W := (· ⊆ D)) (empty_subset _) ?_
  intro d _ b
  apply eq_empty_iff_forall_notMem.mpr
  intro i a
  obtain ⟨j,_,_,n⟩ := b i a
  exact n (p.eq s i j)
end

end
end FastLDMI.Global.Finder
