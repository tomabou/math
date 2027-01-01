import FastLDMI.Arms.TJ.Seed.Tiny

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Seed

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {X : Site V K} {L P R : List (Site V K)} {u v b : Finset V}
    {i j : V} {Q : V → ℤ}
open Shield

variable [DecidableEq K]

def cleaned (d : Axis V) (B : Matrix V V K) (s D : Finset V) (L : List (Site V K)) :=
  L.map fun X => (normalize d B s D X).result

theorem cleaned_spec (d : Axis V) (w : Sparse h B s D m)
    (p : Slice h B t L) (e : t ⊆ s) :
    Slice h B t (cleaned d B s D L) ∧
      ∀ X ∈ cleaned d B s D L, Child h B s D m X := by
  induction p with
  | nil k => exact ⟨.nil k,by simp [cleaned]⟩
  | one k a c =>
    have y := tiny_spec d k a c w e
    exact ⟨y.1,by simpa [cleaned] using y.2⟩
  | @join u v l f g T P R Y Z a b c z x y _ _ ih jh =>
    have g' : ∀ X ∈ P, Outside B s X := fun X r => outside_large x y c z e r
    have p : cleaned d B s D P = P :=
      (List.map_congr_left (g:=id) fun X h => normalize_eq (g' X h)).trans (List.map_id P)
    have r : u ⊆ s := subset_trans subset_union_left e
    obtain ⟨i,k⟩ := ih (subset_trans y.march.sub r)
    obtain ⟨j,t⟩ := jh (subset_trans subset_union_right e)
    have h : cleaned d B s D (P ++ T ++ R) =
        P ++ cleaned d B s D T ++ cleaned d B s D R := by
      unfold cleaned at *
      rw [List.map_append,List.map_append,p]
    rw [h]
    refine ⟨.join a b c z x y i j,?_⟩
    intro X l
    rcases List.mem_append.mp l with u|v
    · rcases List.mem_append.mp u with f|g
      · obtain ⟨m,n,_⟩ := y.march.member f
        exact (g' X f).child (subset_trans n r) w (x.clean.restrict n m.whole) m
      exact k _ g
    exact t _ v

end Seed

end
end FastLDMI.Arms.TJ
