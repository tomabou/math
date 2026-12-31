import Rank2.Forest.ExposureSecond

/-! The first phase grows a connected family of forks with
a common pole. Each retained directed link is charged twice
at most when recording its two defect directions. -/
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


def rays (r : Fin m) : Schedule m := Finset.univ.image (fun a => Tag.edge a r)

def spreadMarks (T : Span X) : Schedule m :=
  T.arcs.image (fun p => Tag.large p.1 p.2)

structure Crown (x y r : Fin m) where
  X : Set (Fin m)
  first : x ∈ X
  second : y ∈ X
  outside : r ∉ X
  tree : Span X
  net : Net x r y

namespace Crown
variable {B : Crown x y r}

structure Holds (B : Crown x y r) (W : Cells m K) : Prop where
  reached : B.net.Live W
  adjacent : ∀ u ∈ B.X, Edge W u r
  linked : ∀ ⦃i j⦄, (i,j) ∈ B.tree.arcs → Fork W i j r

def top (B : Crown x y r) : Claim m := fun _ _ W => B.Holds W

def save (B : Crown x y r) :=
  B.net.schedule ∪ rays r ∪ spreadMarks B.tree

theorem size (B : Crown x y r) : B.save.card ≤ 16*m := by
  unfold save
  apply (Finset.card_union_le ..).trans
  have h₁ := Finset.card_union_le B.net.schedule (rays r)
  have h₂ := B.net.size_schedule
  have h₃ : (rays r).card ≤ m := Finset.card_image_le.trans (by simp)
  have h₄ : (spreadMarks B.tree).card ≤ 2*m := Finset.card_image_le.trans B.tree.size
  omega

theorem Holds.keep (h : B.Holds W) (hs : Saved B.save W Z) : B.Holds Z := by
  have ha : ∀ u ∈ B.X, Edge Z u r := fun u hu =>
    hs (.edge u r) (by
      simp only [save,Finset.mem_union]
      exact .inl (.inr (Finset.mem_image_of_mem (fun a => Tag.edge a r)
        (Finset.mem_univ u)))) (h.adjacent u hu)
  have ht : ∀ ⦃i j⦄, (i,j) ∈ B.tree.arcs → defect Z i j ≠ 0 :=
    fun {i j} e => hs (.large i j) (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : PairAt m => Tag.large p.1 p.2) e)) (h.linked e).large
  refine ⟨h.reached.keep hs (fun _ e => by
    simp only [save,Finset.mem_union]; exact .inl (.inl e)),ha,?_⟩
  intro i j hij
  have hji := B.tree.symm hij
  exact ⟨ha _ (B.tree.inside hij),ha _ (B.tree.inside hji),ht hij,ht hji⟩

def extend (B : Crown x y r) (hr : r ≠ t) (D : Span (insert t B.X)) :
    Crown x y r :=
  ⟨insert t B.X,Set.mem_insert_of_mem _ B.first,Set.mem_insert_of_mem _ B.second,
    by simpa using And.intro hr B.outside,D,B.net⟩

theorem Holds.extend (h : B.Holds W) (hr : r ≠ t) (D : Span (insert t B.X))
    (hj : ∀ ⦃i j⦄, (i,j) ∈ D.arcs → Join B.tree u t i j) (hf : Fork W u t r) :
    (B.extend hr D).Holds W := by
  refine ⟨h.reached,?_,?_⟩
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with e|e
    · subst v; exact hf.right
    exact h.adjacent _ e
  intro i j hi
  rcases hj hi with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.linked e
  · exact hf
  exact hf.swap

def Next (B : Crown x y r) (q : Game m) (i b : ℕ) :=
  ∀ D : Crown x y r, B.X.ncard < D.X.ncard → q i b D.top

end Crown
end Rank2.Expose.Play

