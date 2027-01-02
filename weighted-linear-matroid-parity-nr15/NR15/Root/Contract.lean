import NR15.Root.Packet

/-! Cycle contractions. A winning representative is reused, while
the second representative is charged once and discarded. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open Matrix Finset
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
  {K : Matrix I I F} {i j : I} {S C D M N V : Finset I}
  {L : I → H} {t : Trial K L} {b w : Bool} {p q : Option I}

def CompareOpt (t : Trial K L) (p q : Option I) (b : Bool) (M : Finset I) : Prop :=
  match p,q with
  | some i,some j => t.Compare i j b M
  | _,_ => b = true ∧ M = ∅

def winner (p q : Option I) := p.or q

namespace Packet
theorem transfer (u : Packet t C p M true) (v : Packet t D q N true)
    (g : CompareOpt t p q b V) (s : t.target S) (a : C ⊆ S) (d : D ⊆ S) :
    b = true ∧ V ⊆ S := by
  cases p <;> cases q <;> simp only [CompareOpt] at g
  · exact ⟨g.1,g.2 ▸ empty_subset _⟩
  · exact ⟨g.1,g.2 ▸ empty_subset _⟩
  · exact ⟨g.1,g.2 ▸ empty_subset _⟩
  exact g.1 _ s (a (u.lead _ rfl).1) (d (v.lead _ rfl).1)

theorem winner_ext (g : CompareOpt t p q true V) :
    ∃ c d : F, ∀ x ∉ V,
      col K p x = c * col K (winner p q) x ∧ col K q x = d * col K (winner p q) x := by
  cases p <;> cases q
  · exact ⟨0,0,fun _ _ => by simp [col]⟩
  · exact ⟨0,1,fun _ _ => by simp [winner,col]⟩
  · exact ⟨1,0,fun _ _ => by simp [winner,col]⟩
  simp only [CompareOpt] at g
  obtain ⟨r,z⟩ := g.2 rfl
  exact ⟨1,r,fun x m => by simpa [winner,col] using z x m⟩

theorem merge (u : Packet t C p M true) (v : Packet t D q N true)
    (a : t.Forces C D) (d : t.Forces D C) (g : CompareOpt t p q b V) :
    Packet t (C ∪ D) (winner p q) (M ∪ N ∪ V) b := by
  have r : t.Forces (C ∪ D) C := u.tied.left d
  have s : t.Forces (C ∪ D) D := a.left v.tied
  refine ⟨u.present.mono subset_union_left,?_,r.join s,?_,?_,?_⟩
  · intro i k
    cases p with
    | none =>
      have h := v.lead i k
      exact ⟨mem_union_right _ h.1,h.2⟩
    | some j =>
      have h := u.lead i k
      exact ⟨mem_union_left _ h.1,h.2⟩
  · refine ((r.trans u.need u.present).join (s.trans v.need v.present)).join ?_
    exact fun _ e _ h j => (u.transfer v g e (r _ e _ h j) (s _ e _ h j)).2
  · exact fun _ e h => (u.transfer v g e (subset_union_left.trans h)
      (subset_union_right.trans h)).1
  intro h i k
  subst b
  obtain ⟨c,d,z⟩ := winner_ext g
  rcases mem_union.mp k with l|l
  · obtain ⟨e,f⟩ := u.exterior rfl i l
    refine ⟨e*c,fun x m n => ?_⟩
    simp only [mem_union,not_or] at m n
    rw [f _ m.1 n.1.1,(z x n.2).1,mul_assoc]
  obtain ⟨e,f⟩ := v.exterior rfl i l
  refine ⟨e*d,fun x m n => ?_⟩
  simp only [mem_union,not_or] at m n
  rw [f _ m.2 n.1.2,(z x n.2).2,mul_assoc]

theorem from_slot (u : Packet t C p M b) (v : Packet t D q N w)
    (hi : i ∈ C) (hj : j ∈ D) (e : L i = L j) : t.Forces C D := by
  intro S h k m l
  exact v.tied _ h _ hj ((t.proper h).2.2.1 _ (u.tied _ h _ m l hi) _ e.symm)

theorem peeled (a : C.Nonempty)
    (k : C ⊆ peel K L S)
    (z : ∀ i ∈ C, hits K i ∩ peel K L S ⊆ C)
    (r : ∀ T, (sparseTrial K L S).target T → ∀ i ∈ C, i ∈ T → C ⊆ T)
    (b : ∀ i ∈ C, hits K i \ peel K L S ⊆ M)
    (v : ∀ j ∈ M, ∃ i ∈ C, K j i ≠ 0) :
    Packet (sparseTrial K L S) C none M true := by
  refine ⟨a,fun _ e => (by cases e),r,?_,fun _ _ _ => rfl,?_⟩
  · intro _ h _ m y j e
    obtain ⟨i,u,w⟩ := v _ e
    exact sparse_forces h (k u) (r _ h _ m y u) (mem_hits.mpr w)
  intro _ i m
  refine ⟨0,fun x p q => ?_⟩
  rw [zero_mul]
  by_contra n
  have h := mem_hits.mpr n
  by_cases e : x ∈ peel K L S
  · exact p (z _ m (mem_inter.mpr ⟨h,e⟩))
  exact q (b _ m (mem_sdiff.mpr ⟨h,e⟩))

end Packet

end NR15.Root.DNS
