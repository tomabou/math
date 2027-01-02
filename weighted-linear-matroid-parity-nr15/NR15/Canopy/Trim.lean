import NR15.Canopy.Log
import NR15.Canopy.Domains
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canopy

open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader.Collect
open NR53.Branched NR53.Wedge NR53.Repair.Actual Old
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Fin m} {L : ℕ → Set (Fin n)} {J : ℕ → Set (Fin m)}
  {e : Fin m ↪ Fin n} {U V : Set (Fin n)}
open NR53.Phys.Reader
open NR53.Phys.Reader.Collect
open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {xs ys : List (Slip F (Fin n))} {P : ℕ → Set (Fin n)}
  {u v : List (Set (Fin n))}

theorem broad_mem (c : U ∈ xs.map Slip.domain) (d : ¬ Tiny U) :
    U ∈ (Fold.broad xs).map Slip.domain := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp c
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,by simp [Fold.tiny,d]⟩,rfl⟩

theorem broad_size (c : U ∈ (Fold.broad xs).map Slip.domain) : ¬Tiny U := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp c
  simpa [Fold.tiny] using (List.mem_filter.mp h).2

theorem reduce (v : Names L (xs.map Slip.domain)) (w : Names P ((broad (Fold.fold xs)).map Slip.domain))
    (d : Seq L 0 xs.length) : Seq P 0 (broad (Fold.fold xs)).length := by
  have j := domains xs
  have b : (broad (Fold.fold xs)).Sublist (Fold.fold xs) := List.filter_sublist
  obtain ⟨g,k,e,h⟩ := placement v w ((b.map _).trans j.1)
  rw [List.length_map] at h e k
  rw [List.length_map] at k
  refine d.by_subsequence k e h ?_
  intro i h o r a y
  have m := broad_size (w.contains (k:=i) (by rw [List.length_map];exact h))
  have p := w.lists (broad_mem (j.2 _ (v.contains (k:=o) (by rw [List.length_map];exact r)))
    (fun g => m (tiny_sub a y g)))
  rwa [List.length_map] at p

def Sorted (n : ℕ) (κ : Replace.Packet F) := Seq (Old.area n κ) 0 κ.1

theorem Sorted.trim (d : Sorted n f) (u : Reduce.Peel.Trace n f g) : Sorted n g := by
  obtain ⟨xs,p,q⟩ := u
  unfold Sorted at d ⊢
  rw [p.1] at d
  rw [q.1]
  exact reduce (names_read p.2) (names_read q.2) d

theorem Sorted.same (d : Sorted n f) (h : f.1 = g.1)
    (u : ∀ i < f.1, Old.area n f i = Old.area n g i) : Sorted n g := by
  unfold Sorted at *
  rw [← h]
  intro k l a b c
  rw [← u _ (b.trans c),← u _ c]
  rcases d k l a b c with q|⟨t,m,y,g,j,w⟩
  · exact Or.inl q
  refine Or.inr ⟨t,m,y,?_⟩
  rw [← u _ (y.trans c)]
  exact ⟨g,j,w⟩


end NR15.Canopy
