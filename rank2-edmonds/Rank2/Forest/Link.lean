import Rank2.Online.Address
import Rank2.Forest.Similarity
import Rank2.Forest.Requests

/-!
# Restricting a varying component to one edge
Agreement of the input lines and both directional ratios on every
edge gives agreement of the two lines of the entire tree. A repeated
endpoint represents a singleton. Thus all further steps of the
variation search need just two preselected vertices per obligation.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal

structure Link (m : ℕ) where
  i : Fin m
  j : Fin m

variable {m : ℕ} {K : Type} [Field K] {B A : Support m} {T : Tree B}
    {C D : Mid m K} {b d : Right m K} {e : Link m} {i j : Fin m}

def Link.sites (e : Link m) := pairMask e.i e.j

def Link.tree (e : Link m) : Tree e.sites where
  root := e.j
  parent := fun _ => e.j
  depth := fun k => if k = e.j then 0 else 1
  mem := by simp [Link.sites,pairMask]
  rooted := rfl
  base := by simp
  stays := by simp [Link.sites,pairMask]
  up := by intro k _ hk; simp [hk]

def link (T : Tree B) (i : Fin m) : Link m := ⟨i,T.parent i⟩

def links (T : Tree B) : List (Link m) :=
  (Online.ordered (Finset.univ.filter fun i => B i)).map (link T)

theorem links_length (T : Tree B) : (links T).length = count B := by simp [links,count]

theorem mem_links : e ∈ links T ↔ B e.i = true ∧ T.parent e.i = e.j := by
  rcases e with ⟨i,j⟩
  simp [links,link]

theorem Link.left (e : Link m) : e.sites e.i = true := by simp [Link.sites,pairMask]

theorem Link.right (e : Link m) : e.sites e.j = true := by simp [Link.sites,pairMask]

theorem Link.inside (he : e ∈ links T) : Inside e.sites B := by
  obtain ⟨hi,hj⟩ := mem_links.mp he
  intro k hk
  rcases pair_cases hk with rfl|rfl
  · exact hi
  · exact hj ▸ T.stays _ hi

structure Safe (e : Link m) (C : Mid m K) (b : Right m K) : Prop where
  live : Live e.sites b
  orient : e.tree.Oriented C b

theorem Link.safe (he : e ∈ links T) (hl : Live B b) (ho : T.Oriented C b) : Safe e C b := by
  refine ⟨fun i hi => hl i (Link.inside he i hi),?_⟩
  intro k hk hn
  change k ≠ e.j at hn
  have heq := (pair_cases hk).resolve_right hn
  subst k
  obtain ⟨hi,hj⟩ := mem_links.mp he
  have hur : e.i ≠ T.root := by
    intro hh
    rw [hh,T.rooted] at hj
    exact hn (hh.trans hj)
  have h := ho _ hi hur
  rw [hj] at h
  exact h

theorem Link.similar (he : e ∈ links T) (hs : Similar T C D b d) :
    Similar e.tree C D b d := by
  obtain ⟨x,hx⟩ := hs.along
  refine ⟨⟨x,fun i hi => hx i (Link.inside he i hi)⟩,?_⟩
  intro k hk hn
  change k ≠ e.j at hn
  have heq := (pair_cases hk).resolve_right hn
  subst k
  obtain ⟨hi,hj⟩ := mem_links.mp he
  have hur : e.i ≠ T.root := by
    intro hh
    rw [hh,T.rooted] at hj
    exact hn (hh.trans hj)
  simpa [Tree.ratio,Link.tree,hj] using hs.ratios _ hi hur

theorem similarity (hl : Live B b) :
    Similar T C D b d ↔ ∀ e ∈ links T, Similar e.tree C D b d := by
  refine ⟨fun h _ he => Link.similar he h,?_⟩
  intro h
  have he (i) (hi : B i = true) := h (link T i) (mem_links.mpr ⟨hi,rfl⟩)
  obtain ⟨x,hx⟩ := (he T.root T.mem).along
  refine ⟨⟨x,?_⟩,?_⟩
  · apply T.descend (P := fun k => col d k = x • col b k) (hx _ (Link.left _))
    intro i hi _ ih
    obtain ⟨y,hy⟩ := (he i hi).along
    have hh : y = x := by
      apply smul_left_injective K (hl _ (T.stays _ hi))
      exact (hy _ (Link.right _)).symm.trans ih
    exact hh ▸ hy _ (Link.left _)
  · intro i hi hn
    exact (he i hi).ratios i (Link.left _) (by
      change i ≠ T.parent i
      intro h
      have h' := T.up i hi hn
      rw [←h] at h'
      omega)

end Rank2.Forest.Secant

