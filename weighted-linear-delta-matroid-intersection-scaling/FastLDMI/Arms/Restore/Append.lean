import FastLDMI.Arms.Restore.Reopen

/-! # Appending independently opened residues at the end -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}


variable {P : Finset I} {N : Finset V} {R : I → Finset V}


variable {Q : List I} {E : I → List (Site V K)}

theorem march_joined (n : Q.Nodup)
    (c : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → Cross C (R i) (R j) 0 0)
    (s : ∀ i ∈ Q, March h C (R i) (E i) ∅) :
    March h C (Q.toFinset.biUnion R) (Q.flatMap E) ∅ := by
  induction Q with
  | nil => simpa using March.nil (h := h) (B := C) ∅
  | cons i Q ih =>
    obtain ⟨d,q⟩ := List.nodup_cons.mp n
    have k (j) (m : j ∈ Q.toFinset) : Cross C (R i) (R j) 0 0 :=
      c i (.head _) j (.tail _ (List.mem_toFinset.mp m))
        (fun e => d (e.symm ▸ List.mem_toFinset.mp m))
    have l : Cross C (R i) (Q.toFinset.biUnion R) 0 0 := by
      constructor
      · refine disjoint_left.mpr (fun x v w => ?_)
        obtain ⟨j,m,y⟩ := mem_biUnion.mp w
        exact disjoint_left.mp (k j m).disjoint v y
      intro x v y w
      obtain ⟨j,m,u⟩ := mem_biUnion.mp w
      exact (k j m).entries _ v _ u
    rw [List.toFinset_cons,biUnion_insert,List.flatMap_cons]
    exact ((s _ (.head _)).finish l).join
      (ih q (fun j m t u => c j (.tail _ m) t (.tail _ u)) (fun j m => s j (.tail _ m)))

theorem Restarted.append (p : Restarted h C S D A M P N R)
    (l : March h C (keep A P) L ∅) (u : ∀ X ∈ L, ∃ i ∈ P, A i = X)
    (n : Q.Nodup) (e : Q.toFinset = M)
    (s : ∀ i ∈ M, March h C (R i) (E i) ∅) :
    March h C (keep A P ∪ M.biUnion R) (L ++ Q.flatMap E) ∅ := by
  have b : Disjoint (keep A P) (M.biUnion R) := by
    refine disjoint_left.mpr (fun x v w => ?_)
    obtain ⟨i,m,y⟩ := mem_biUnion.mp v
    obtain ⟨j,n,z⟩ := mem_biUnion.mp w
    exact disjoint_left.mp (p.join i m j n).disjoint y z
  have g := l.lift b (fun X m x v y w => by
    obtain ⟨i,k,rfl⟩ := u _ m
    obtain ⟨j,n,z⟩ := mem_biUnion.mp w
    exact (p.join i k j n).entries _ v _ z)
  rw [empty_union] at g
  have y : ∀ i ∈ Q, i ∈ M := fun i m => e ▸ List.mem_toFinset.mpr m
  apply g.join
  rw [← e]
  exact march_joined n (fun i m j t => p.independent i (y _ m) j (y _ t))
    (fun i m => s _ (y _ m))

theorem Restart.shrink (p : Restart h B C S D F U A T M P N R)
    (m : i ∈ M) (s : Slice h C (R i) L) (e : X ∈ L) :
    2 * X.zone.card ≤ (A i).zone.card := by
  have v := card_lt_card (p.small m)
  have n := s.clean.whole.even s.clean.binary
  have a := (p.cut.active i (p.cut.via m)).whole.even p.cut.clean.binary
  have z := card_le_card (s.march.member e).2.1
  have j := s.size e
  omega

end FastLDMI.Arms.Restore
