import GeneralMatching.Blossom.Merge

/-! 縮約で交互森と未被覆数を保存する。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {p q r : Road}


namespace Merge
variable (m : Merge B B' S z)
include m

theorem root (hi : i ∈ B.R) : joinTo S z i ∈ B'.R := by
  rw [m.roots,joinTo]
  split
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hi,by assumption⟩)

theorem old (hi : i ∈ B.R) (ne : i ≠ j) : i ≠ joinTo S z j := by
  unfold joinTo
  split
  · exact fun e => m.new (e ▸ hi)
  · exact ne

theorem arc (a : Arc B i e j) (o : i ∉ S) : Arc B' i e (joinTo S z j) := by
  have eq : joinTo S z i = i := if_neg o
  have ne := m.old a.left a.ne
  exact eq ▸ m.image _ _ _ a (eq.symm ▸ ne)

theorem stays (a : Arc B i e j) (o : i ∉ S) (p : j ∉ S) : Arc B' i e j := by
  have eq : joinTo S z j = j := if_neg p
  exact eq ▸ m.arc a o

end Merge

structure Merged (B B' : Board) (s t : Paint) (S : Nodes) (a z : ℕ) : Prop where
  merge : Merge B B' S z
  shrink : Shrink B s S a
  unique : ∀ {i}, i ∈ S → i ∈ B.R → s i = start → i = a
  stem : t z = s a
  same : ∀ i ∈ B.R, i ∉ S → t i = s i

namespace Merged
variable (m : Merged B B' s t S a z)
include m

theorem atRoot (hi : i ∈ B.R) (ok : i ∈ S → i = a) : t (joinTo S z i) = s i := by
  unfold joinTo; split
  · exact m.stem.trans (congrArg s (ok (by assumption)).symm)
  · exact m.same _ hi (by assumption)

theorem lift (hi : i ∈ B'.R) : ∃ u ∈ B.R, (u ∈ S → u = a) ∧ i = joinTo S z u ∧ t i = s u := by
  rw [m.merge.roots] at hi
  rcases mem_insert.mp hi with rfl|hm
  · exact ⟨_,(mem_light.mp m.shrink.top).1,fun _ => rfl,(if_pos m.shrink.base).symm,m.stem⟩
  obtain ⟨u,v⟩ := mem_sdiff.mp hm
  exact ⟨_,u,fun h => (v h).elim,(if_neg v).symm,m.same _ u v⟩

theorem outer (hi : i ∈ light B s) : Outer t (joinTo S z i) := by
  rw [Outer,joinTo]
  split
  · rw [m.stem]; exact (mem_light.mp m.shrink.top).2
  · rw [m.same _ (mem_light.mp hi).1 (by assumption)]; exact (mem_light.mp hi).2

theorem keep (h : Hop B s i j f e k) (o : j ∉ S) :
    Hop B' t (joinTo S z i) j f e (joinTo S z k) := by
  have eq := m.atRoot h.enter.left (fun hi => by_contra (fun ne => o ((m.shrink.same h).mpr ⟨hi,ne⟩)))
  exact ⟨(m.merge.arc h.enter.symm o).symm,m.merge.arc h.leave o,
    (m.same _ h.leave.left o).trans h.label,eq.trans h.child,m.outer h.parent_mem⟩

theorem inside (w : i ∈ S → i = a) (hj : Inner s i) : i ∉ S :=
  fun hi => not_outer hj ((w hi).symm ▸ (mem_light.mp m.shrink.top).2)

theorem ground (l : Forest B s) : Ground B' t := by
  intro P base step i hi u
  obtain ⟨y,hy,ok,rfl,eq⟩ := m.lift hi
  have oy : Outer s y := by rw [Outer,←eq]; exact u
  apply l.ground (fun x => P (joinTo S z x)) _ _ _ hy oy
  · intro x hx st
    by_cases hx' : x ∈ S
    · rw [joinTo,if_pos hx']
      exact base z (m.merge.roots.symm ▸ mem_insert_self ..) (m.stem.trans ((m.unique hx' hx st) ▸ st))
    exact base _ (m.merge.root hx) ((m.atRoot hx (fun h => (hx' h).elim)).trans st)
  · intro x j f e k h pk
    by_cases hj : j ∈ S
    · rw [joinTo,if_pos ((m.shrink.same h).mp hj).1]
      rw [joinTo,if_pos (m.shrink.parent h hj)] at pk
      exact pk
    exact step _ _ _ _ _ (m.keep h hj) pk


theorem count : (free B s).card = (free B' t).card := by
  have norm {x} (hx : x ∈ free B s) (u : x ∈ S) : x = a :=
    m.unique u (mem_free.mp hx).1 (mem_free.mp hx).2
  apply card_bij (fun i _ => joinTo S z i)
  · intro i hi
    obtain ⟨hx,h⟩ := mem_free.mp hi
    exact mem_free.mpr ⟨m.merge.root hx,(m.atRoot hx (norm hi)).trans h⟩
  · intro i hi j hj eq
    by_cases x : i ∈ S
    · rw [joinTo,if_pos x] at eq
      by_cases y : j ∈ S
      · exact (norm hi x).trans (norm hj y).symm
      rw [joinTo,if_neg y] at eq
      exact (m.merge.new (eq.symm ▸ (mem_free.mp hj).1)).elim
    by_cases y : j ∈ S
    · rw [joinTo,if_neg x,joinTo,if_pos y] at eq
      exact (m.merge.new (eq ▸ (mem_free.mp hi).1)).elim
    rwa [joinTo,if_neg x,joinTo,if_neg y] at eq
  · intro i hi
    obtain ⟨hx,h⟩ := mem_free.mp hi
    obtain ⟨u,hu,_,eq,t⟩ := m.lift hx
    exact ⟨u,mem_free.mpr ⟨hu,t.symm.trans h⟩,eq.symm⟩

theorem legal (h : Legal B s d) : Legal B' t d := by
  refine ⟨⟨?_,?_,?_,m.ground h.toForest⟩,m.count.symm.trans h.count⟩
  · intro i hi e he
    obtain ⟨u,hu,_,eq,a⟩ := m.lift hi
    obtain ⟨v,w,b⟩ := h.wait _ hu _ (a.symm.trans he)
    have x : u ∉ S := fun ht => m.shrink.busy _ ht (far_iff.mpr ⟨_,a.symm.trans he⟩)
    have y : v ∉ S := fun ht => m.shrink.busy _ ht (far_iff.mpr ⟨_,b⟩)
    rw [joinTo,if_neg x] at eq
    subst i
    exact ⟨_,m.merge.stays w x y,(m.same _ w.right y).trans b⟩
  · intro j hj e f he
    obtain ⟨u,hu,ok,eq,a⟩ := m.lift hj
    obtain ⟨i,k,w⟩ := h.pair _ hu _ _ (a.symm.trans he)
    have x := m.inside ok w.inner
    rw [joinTo,if_neg x] at eq
    subst j
    exact ⟨_,_,m.keep w x⟩
  · intro i hi j he
    obtain ⟨u,hu,ok,eq,a⟩ := m.lift hi
    obtain ⟨f,e,k,w⟩ := h.up _ hu _ (a.symm.trans he)
    have x : j ∉ S := fun t => ((m.shrink.same w).mp t).2 (ok ((m.shrink.same w).mp t).1)
    subst i
    exact ⟨_,_,_,m.keep w x⟩


end Merged
end
end GM.Search

