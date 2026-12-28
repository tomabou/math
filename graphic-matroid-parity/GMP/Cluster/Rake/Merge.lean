import GMP.Cluster.Rake.Tree

/-!
# Moving a child's contents up one slot

Compression removes an internal vertex of degree two. Raking removes
a leaf adjacent to a vertex of degree three. In either case, the
slot of the upper cluster stays in place.
-/

namespace GMP.Cluster.Rake

open Finset

variable {N c i x y z w : ℕ} {a : Slots}

theorem Arbor.replace_child (h : Arbor N a) (p : Legal a x y) (i z : ℕ) :
    (replace a x y i).has z ↔ (Child a x z ∧ z ≠ y) ∨ Child a y z := by
  have live := (h.below _ _ p.child).2
  by_cases unary : (a x).right = 0
  · have no : ¬ (Child a x z ∧ z ≠ y) := by
      rintro ⟨⟨_,p₁,a₁⟩,diff⟩
      have p₂ := p.child.2.1
      have a₂ := p.child.2.2
      omega
    rw [or_iff_right no,Child,and_iff_right live]
    rw [replace,ite_eq_left unary]
    rfl
  obtain ⟨hit,ne,all⟩ := h.sibling p.child unary
  have no : ¬ Child a y z := h.no_child (p.leaf unary)
  have link : (replace a x y i).has z ↔ z = Rake.sibling (a x) y := by
    rw [replace,ite_eq_right unary]
    change (0 < z ∧ (z = Rake.sibling (a x) y ∨ z = 0)) ↔ _
    constructor
    · rintro ⟨pos,eq|eq⟩
      · exact eq
      omega
    rintro rfl
    exact ⟨hit.2.1,.inl rfl⟩
  rw [link,or_iff_left no]
  exact ⟨by rintro rfl; exact ⟨hit,ne⟩,fun both => all z both.1 both.2⟩

theorem Arbor.arc (h : Arbor N a) (p : Legal a x y) (pos : 0 < i) (z w : ℕ) :
    Child (change a x y i) z w ↔
      z ≠ y ∧ ((Child a z w ∧ w ≠ y) ∨ (z = x ∧ Child a y w)) := by
  by_cases nx : z = x
  · subst z
    have ne := (h.below _ _ p.child).1.ne
    have live := (h.live_change p pos x).mpr ⟨p.child.1,ne⟩
    rw [Child,and_iff_right live,changed,h.replace_child p]
    simp [ne]
  by_cases ny : z = y
  · subst z
    rw [Child,h.live_change p pos]
    simp
  have no (ch : Child a z w) : w ≠ y := by
    rintro rfl
    exact nx (h.unique _ _ _ ch p.child)
  rw [Child,h.live_change p pos,and_iff_left ny,unchanged nx ny]
  change Child a z w ↔ _
  simp [nx,ny,and_iff_left_of_imp no]

theorem Arbor.merged (h : Arbor N a) (p : Legal a x y) (pos : 0 < i) :
    Arbor N (change a x y i) := by
  have arc := h.arc p pos
  have live := h.live_change p pos
  obtain ⟨xy,hy⟩ := h.below _ _ p.child
  have gt : 1 < y := (h.bound _ p.child.1).1.trans_lt xy
  refine ⟨(live 1).mpr ⟨h.root,gt.ne⟩,fun z hz => h.bound _ ((live _).mp hz).1,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨lt,ny⟩ := (live _).mp hz
    by_cases nx : z = x
    · subst z
      rw [changed,replace]
      split
      · exact h.aligned _ hy
      exact fun bad => (Nat.lt_irrefl 0 bad).elim
    rw [unchanged nx ny]
    exact h.aligned _ lt
  · intro z w edge
    rcases (arc _ _).mp edge with ⟨_,⟨e,ne⟩|⟨rfl,e⟩⟩
    · obtain ⟨lt,l⟩ := h.below _ _ e
      exact ⟨lt,(live _).mpr ⟨l,ne⟩⟩
    obtain ⟨lt,l⟩ := h.below _ _ e
    exact ⟨xy.trans lt,(live _).mpr ⟨l,lt.ne'⟩⟩
  · intro z hz lo
    obtain ⟨lz,ny⟩ := (live _).mp hz
    obtain ⟨w,e⟩ := h.above z lz lo
    by_cases eq : w = y
    · subst w
      exact ⟨x,(arc _ _).mpr ⟨xy.ne,.inr ⟨rfl,e⟩⟩⟩
    exact ⟨w,(arc _ _).mpr ⟨eq,.inl ⟨e,ny⟩⟩⟩
  intro u v z a b
  rcases (arc _ _).mp a with ⟨nu,⟨e,_⟩|⟨hx,e⟩⟩ <;>
    rcases (arc _ _).mp b with ⟨nv,⟨f,_⟩|⟨hy,f⟩⟩
  · exact h.unique _ _ _ e f
  · exact (nu (h.unique _ _ _ e f)).elim
  · exact (nv (h.unique _ _ _ f e)).elim
  exact hx.trans hy.symm

theorem Indexed.merged (h : Indexed N c a) (p : Legal a x y) :
    Indexed N (c+1) (change a x y (c+1)) := by
  let b := change a x y (c+1)
  have old (z : ℕ) (hz : Live b z) : Live a z ∧ z ≠ y :=
    (h.live_change p (Nat.succ_pos c) _).mp hz
  refine ⟨h.toArbor.merged p (Nat.succ_pos _),?_,?_⟩
  · intro z hz
    by_cases eq : z = x
    · subst z; rw [changed,replace_id]
    rw [unchanged eq (old z hz).2]
    exact (h.cap _ (old z hz).1).trans (Nat.le_succ _)
  intro u lu v lv same
  obtain ⟨a₁,n₁⟩ := old _ lu
  obtain ⟨a₂,n₂⟩ := old _ lv
  by_cases ux : u = x
  · subst u
    by_contra vx
    rw [changed,replace_id,unchanged (Ne.symm vx) n₂] at same
    have := h.cap _ a₂
    omega
  rw [unchanged ux n₁] at same
  by_cases vx : v = x
  · subst v
    rw [changed,replace_id] at same
    have := h.cap _ a₁
    omega
  rw [unchanged vx n₂] at same
  exact h.injective _ a₁ _ a₂ same

theorem Arbor.count_merge (h : Arbor N a) (p : Legal a x y) (pos : 0 < i) :
    count N (change a x y i) + 1 = count N a := by
  have eq : vertices N (change a x y i) = (vertices N a).erase y := by
    ext z
    rw [(h.merged p pos).member,h.live_change p pos,mem_erase,h.member,and_comm]
  have mem : y ∈ vertices N a := h.member.mpr (h.below _ _ p.child).2
  unfold count
  rw [eq,card_erase_add_one mem]

end GMP.Cluster.Rake
