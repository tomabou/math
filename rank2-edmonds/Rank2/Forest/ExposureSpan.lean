import Rank2.Forest.ExposureRooted

/-! An undirected spanning certificate uses at most two labels
per vertex. Growing a certified set need only retain old labels
or the new pair in either direction. -/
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


variable {A B V : Set (Fin m)} {E F : Fin m → Fin m → Prop}

theorem Reaches.connected (hr : Reaches V {x} E)
    (hx : x ∈ V) (hs : ∀ i ∈ V, ∀ j ∈ V, E i j → E j i) :
    Star.Spread E V := by
  intro S hS hn ho
  by_contra he
  by_cases h : x ∈ S
  · obtain ⟨i,hi,j,hj,hij⟩ := hr S hS (Set.singleton_subset_iff.mpr h) he
    exact hj.2 (ho i hi j hj.1 hij)
  have hd : V \ S ≠ V := by
    intro e
    obtain ⟨i,hi⟩ := hn
    exact (show i ∈ V \ S by rw [e]; exact hS hi).2 hi
  obtain ⟨i,hi,j,hj,hij⟩ := hr _ Set.sdiff_subset (Set.singleton_subset_iff.mpr ⟨hx,h⟩) hd
  exact hj.2 (ho.diff hS hs i hi j hj.1 hij)

theorem Reaches.mono (hr : Reaches V A E) (h : ∀ i j, E i j → F i j) :
    Reaches V A F := by
  intro T ht ha he
  obtain ⟨i,hi,j,hj,hij⟩ := hr T ht ha he
  exact ⟨i,hi,j,hj,h _ _ hij⟩

theorem spanning (hc : Star.Spread E X) (hx : x ∈ X)
    (hs : ∀ i ∈ X, ∀ j ∈ X, E i j → E j i) :
    ∃ T : Span X, ∀ ⦃i j⦄, (i,j) ∈ T.arcs → E i j := by
  have hr : Reaches X {x} E := fun T ht hxt he =>
    hc.edge ht ⟨x,hxt (by simp)⟩ he
  obtain ⟨S,hsz,hr,ha⟩ := sparse hr (Set.singleton_subset_iff.mpr hx)
  let A := S ∪ S.image Prod.swap
  have hk : A.card ≤ 2*m := by
    have h' := Finset.card_image_le (s := S) (f := Prod.swap)
    exact (Finset.card_union_le ..).trans (by omega)
  have hm (i j) : (i,j) ∈ A ↔ (i,j) ∈ S ∨ (j,i) ∈ S := by
    rw [Finset.mem_union]
    simp [Finset.mem_image,Prod.ext_iff,and_comm]
  have hv : ∀ {i j}, (i,j) ∈ A → (j,i) ∈ A :=
    fun {i j} hij => (hm j i).mpr ((hm i j).mp hij).symm
  have hi : ∀ {i j}, (i,j) ∈ A → i ∈ X :=
    fun {i j} hij => ((hm i j).mp hij).elim (fun e => (ha _ _ e).1) (fun e => (ha _ _ e).2.1)
  have hl := (hr.mono (F := Graph A) fun i j he => (hm i j).mpr (.inl he)).connected hx
    (fun _ _ _ _ e => hv e)
  refine ⟨⟨A,hk,hv,hi,hl⟩,?_⟩
  intro i j he
  rcases (hm i j).mp he with e|e
  · exact (ha _ _ e).2.2
  exact hs _ (hi (hv he)) _ (hi he) (ha _ _ e).2.2

def Join (T : Span X) (u t : Fin m) (i j : Fin m) :=
  (i,j) ∈ T.arcs ∨ i = u ∧ j = t ∨ i = t ∧ j = u

theorem Span.next (T : Span X) (hu : u ∈ X) (t : Fin m) :
    ∃ D : Span (insert t X), ∀ ⦃i j⦄, (i,j) ∈ D.arcs → Join T u t i j := by
  have hs : ∀ i ∈ insert t X, ∀ j ∈ insert t X, Join T u t i j → Join T u t j i := by
    rintro i _ j _ (h|h|h)
    · exact .inl (T.symm h)
    · exact .inr (.inr h.symm)
    exact .inr (.inl h.symm)
  refine spanning ?_ (Set.mem_insert t X) hs
  apply Reaches.connected _ (Set.mem_insert _ _) hs
  intro A ha ht he
  have hat : t ∈ A := ht (by simp)
  by_cases h : u ∈ A
  · have hk : A ∩ X ≠ X := by
      intro e
      exact he (Set.Subset.antisymm ha (Set.insert_subset hat
        (fun i hi => (show i ∈ A ∩ X by rwa [e]).1)))
    obtain ⟨i,hi,j,hj,hij⟩ := T.linked.edge Set.inter_subset_right ⟨u,h,hu⟩ hk
    exact ⟨i,hi.1,j,⟨Set.mem_insert_of_mem _ hj.1,fun e => hj.2 ⟨e,hj.1⟩⟩,.inl hij⟩
  exact ⟨t,hat,u,⟨Set.mem_insert_of_mem _ hu,h⟩,.inr (.inr ⟨rfl,rfl⟩)⟩

theorem two (x y : Fin m) :
    ∃ T : Span ({x,y} : Set (Fin m)), ∀ ⦃i j⦄, (i,j) ∈ T.arcs →
      i = x ∧ j = y ∨ i = y ∧ j = x := by
  let E := fun i j => i = x ∧ j = y ∨ i = y ∧ j = x
  have hs : ∀ i ∈ ({x,y} : Set (Fin m)), ∀ j ∈ ({x,y} : Set (Fin m)), E i j → E j i :=
    fun _ _ _ _ e => e.symm.imp And.symm And.symm
  refine spanning ?_ (show x ∈ ({x,y} : Set (Fin m)) by simp) hs
  apply Reaches.connected _ (show x ∈ ({x,y} : Set (Fin m)) by simp) hs
  intro T ht hx he
  have hy : y ∉ T := fun e => he (Set.Subset.antisymm ht
    (Set.insert_subset (hx (by simp)) (Set.singleton_subset_iff.mpr e)))
  exact ⟨x,hx (by simp),y,⟨by simp,hy⟩,.inl ⟨rfl,rfl⟩⟩

end Rank2.Expose.Play

