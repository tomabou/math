import Rank2.Forest.ExposureDescent

/-! In the second phase a connected subset of nonneighbors of y
grows. The directed tree stays fixed for the whole phase. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


def Net.schedule (N : Net x r w) : Schedule m := N.arcs.image (arcList x r)

theorem Net.size_schedule (N : Net x r w) : N.schedule.card ≤ m :=
  Finset.card_image_le.trans N.size

theorem Net.Live.keep {N : Net x r w} {S : Schedule m}
    (h : N.Live W) (hs : Saved S W Z) (he : N.schedule ⊆ S) : N.Live Z :=
  fun {i j} e => hs (.arc x r i j) (he (Finset.mem_image_of_mem (arcList x r) e)) (h e)

def Span.schedule (T : Span X) : Schedule m :=
  T.arcs.image (fun p => Tag.edge p.1 p.2)

theorem Span.size_schedule (T : Span X) : T.schedule.card ≤ 2*m :=
  Finset.card_image_le.trans T.size

theorem Span.Live.keep {T : Span X} {S : Schedule m}
    (h : T.Live W) (hs : Saved S W Z) (he : T.schedule ⊆ S) : T.Live Z :=
  fun {i j} e => hs (.edge i j) (he (Finset.mem_image_of_mem (fun p : PairAt m => Tag.edge p.1 p.2) e)) (h e)

def marks (y : Fin m) : Schedule m := Finset.univ.image (Tag.large y)

theorem marks_size (y : Fin m) : (marks y).card ≤ m :=
  Finset.card_image_le.trans (by simp)

def pivots (x y r : Fin m) : Schedule m :=
  {.edge x r,.edge y r,.large x y,.large y x}

theorem pivots_size (x y r : Fin m) : (pivots x y r).card ≤ 4 := by
  unfold pivots
  apply (Finset.card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le ..).trans
  simp

theorem keep_fork {S : Schedule m} (h : Fork W x y r) (hs : Saved S W Z)
    (he : pivots x y r ⊆ S) : Fork Z x y r :=
  ⟨hs (.edge x r) (he (by simp [pivots])) h.left,
   hs (.edge y r) (he (by simp [pivots])) h.right,
   hs (.large x y) (he (by simp [pivots])) h.large,
   hs (.large y x) (he (by simp [pivots])) h.small⟩

structure Basin (x y r : Fin m) where
  w : Fin m
  X : Set (Fin m)
  first : x ∈ X
  second : w ∈ X
  avoids : y ∉ X
  outside : r ∉ X
  yr : y ≠ r
  tree : Span X
  net : Net x r w

namespace Basin
variable {B : Basin x y r}

structure Holds (B : Basin x y r) (W : Cells m K) : Prop where
  pivot : Fork W x y r
  reached : B.net.Live W
  live : B.tree.Live W
  large : ∀ u ∈ B.X, defect W y u ≠ 0

def top (B : Basin x y r) : Claim m := fun _ _ W => B.Holds W

def save (B : Basin x y r) :=
  B.net.schedule ∪ B.tree.schedule ∪ marks y ∪ pivots x y r

theorem size (B : Basin x y r) : B.save.card ≤ 16*m := by
  unfold save
  have hd := x.isLt
  apply (Finset.card_union_le ..).trans
  apply Nat.add_le_add_right (Finset.card_union_le ..) _ |>.trans
  have eq := Finset.card_union_le B.net.schedule B.tree.schedule
  have h₁ := B.net.size_schedule
  have h₂ := B.tree.size_schedule
  have h₃ := marks_size y
  have h₄ := pivots_size x y r
  omega

theorem Holds.keep (h : B.Holds W) (hs : Saved B.save W Z) : B.Holds Z :=
  ⟨keep_fork h.pivot hs (by unfold save; exact Finset.subset_union_right),
    h.reached.keep hs (fun _ e => by simp only [save,Finset.mem_union]; exact .inl (.inl (.inl e))),
    h.live.keep hs (fun _ e => by simp only [save,Finset.mem_union]; exact .inl (.inl (.inr e))),
    fun u hu => hs (.large y u) (by
      simp only [save,Finset.mem_union]
      exact .inl (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ u)))) (h.large u hu)⟩

theorem cross (B : Basin x y r) :
    ∃ u ∈ B.X, ∃ t ∉ B.X, t ≠ r ∧ (u,t) ∈ B.net.arcs :=
  B.net.cross B.first B.second B.outside (fun e => B.avoids (e.symm ▸
    (show y ∈ ({r}ᶜ : Set (Fin m)) from B.yr)))

def extend (B : Basin x y r) (ht : y ≠ t) (hr : r ≠ t) (D : Span (insert t B.X)) :
    Basin x y r :=
  ⟨B.w,insert t B.X,Set.mem_insert_of_mem _ B.first,Set.mem_insert_of_mem _ B.second,
    by simpa using And.intro ht B.avoids,by simpa using And.intro hr B.outside,
    B.yr,D,B.net⟩

theorem Holds.extend (h : B.Holds W) (ht : y ≠ t) (hr : r ≠ t)
    (D : Span (insert t B.X)) (hu : u ∈ B.X)
    (hj : ∀ ⦃i j⦄, (i,j) ∈ D.arcs → Join B.tree u t i j)
    (he : Edge W u t) (hn : ¬Edge W y t) (hg : Good (part W (Trio u y t))) :
    (B.extend ht hr D).Holds W := by
  refine ⟨h.pivot,h.reached,?_,?_⟩
  · intro i j hi
    rcases hj hi with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.live e
    · exact he
    exact hg.reverse (i := 0) (j := 2) he
  intro v hv
  rcases Set.mem_insert_iff.mp hv with e|e
  · subst v
    exact at_line hg he (h.large _ hu) hn
  exact h.large _ e

end Basin
end Rank2.Expose.Play

