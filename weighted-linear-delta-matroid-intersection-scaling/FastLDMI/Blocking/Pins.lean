import FastLDMI.Blocking.Market

/-!
Incidence of the two types of forced edges. Orienting them towards
the corresponding entrance leaves at most one outgoing edge per
position. This is the orientation used for sparse construction.
-/
namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers
noncomputable section

variable {U C V K : Type} [DecidableEq U] {m : U → U} {l : Ladder C U}
    {i j x y : U} {c : C} {k : ℕ}


structure Pins (l : Ladder C U) (m : U → U) : Prop where
  invol : ∀ i, m (m i) = i
  privateSlot : ∀ ⦃i⦄, i ∈ l.q.base → m i ∉ l.q.base
  external : Disjoint l.sources (l.q.quad m)
  disjoint : Disjoint l.q.X l.q.Y
  inX : ∀ ⦃y⦄, y ∈ l.q.Y → l.q.head y ∈ l.q.X
  whereX : ∀ ⦃c k⦄, l.Stage c k → l.atStep c k ∈ l.q.X
  allX : ∀ x ∈ l.q.X, ∃ c k, l.Stage c k ∧ l.atStep c k = x
  apartX : ∀ ⦃c k b j⦄, l.Stage c k → l.Stage b j →
    l.atStep c k = l.atStep b j → c = b ∧ k = j
  tip : ∀ ⦃c⦄, c ∈ l.blocks → ∀ ⦃x⦄, l.inherited c = some x → x ∈ l.sources
  unique : ∀ ⦃c b⦄, c ∈ l.blocks → b ∈ l.blocks → ∀ ⦃x⦄,
    l.inherited c = some x → l.inherited b = some x → c = b

def arrow (l : Ladder C U) (m : U → U) (i j : U) :=
  (∃ y ∈ l.q.Y, i = m y ∧ j = m (l.q.head y)) ∨
  ∃ c k, l.Stage c k ∧ l.link c k i ∧ j = l.atStep c k

def pinset (l : Ladder C U) (m : U → U) := l.q.X ∪ l.q.X.image m

def ordinary (l : Ladder C U) := l.sources ∪ l.q.base

def domain (l : Ladder C U) (m : U → U) := l.sources ∪ l.q.quad m

namespace Pins
variable (r : Pins l m)
include r

theorem inj : Function.Injective m := Function.Involutive.injective r.invol

theorem paired : Paired m (l.q.quad m) := by
  refine ⟨?_,fun _ _ => r.invol _,?_⟩
  · intro i hi
    rcases mem_union.mp hi with b|b
    · exact mem_union_right _ (mem_image_of_mem _ b)
    obtain ⟨x,a,rfl⟩ := mem_image.mp b
    rw [r.invol]
    exact mem_union_left _ a
  intro i hi e
  rcases mem_union.mp hi with b|b
  · exact r.privateSlot b (e.symm ▸ b)
  obtain ⟨x,a,rfl⟩ := mem_image.mp b
  rw [r.invol] at e
  exact r.privateSlot a (e ▸ a)

omit r in
theorem inc : l.ordinary ⊆ l.domain m :=
  union_subset_union Subset.rfl subset_union_left

theorem not_source (h : i ∈ l.q.base) : i ∉ l.sources :=
  disjoint_right.mp r.external (mem_union_left _ h)

omit r in
theorem above (h : i ∈ l.q.base) : m i ∈ l.domain m :=
  mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))

theorem below (h : i ∈ l.q.base) : m i ∉ l.ordinary := by
  intro a
  rcases mem_union.mp a with b|b
  · exact disjoint_left.mp r.external b (mem_union_right _ (mem_image_of_mem _ h))
  exact r.privateSlot h b

theorem hooked (s : l.Stage c k) (u : l.link c k i) :
    i ∈ l.sources ∨ i ∈ l.q.Y := by
  cases k with
  | zero => exact .inl (r.tip s.1 u)
  | succ k => exact .inr u.1

theorem hookOrdinary (s : l.Stage c k) (u : l.link c k i) : i ∈ l.ordinary := by
  rcases r.hooked s u with a|a
  · exact mem_union_left _ a
  exact mem_union_right _ (Selector.right a)

omit r [DecidableEq U] in
theorem hookNeeds (s : l.Stage c k) (u : l.link c k i) : l.hook (l.atStep c k) := by
  refine ⟨_,_,s,?_,rfl⟩
  cases k with
  | zero => exact .inr (by rw [show l.inherited c = some i from u]; simp)
  | succ k => exact needs_succ ..

theorem range (a : l.arrow m i j) : i ∈ l.domain m ∧ j ∈ l.domain m := by
  rcases a with ⟨y,h,rfl,rfl⟩|⟨c,k,s,u,rfl⟩
  · exact ⟨above (Selector.right h),above (Selector.left (r.inX h))⟩
  exact ⟨inc (r.hookOrdinary s u),inc (mem_union_right _ (Selector.left (r.whereX s)))⟩

theorem aim (a : l.arrow m i j) : j ∈ l.pinset m := by
  rcases a with ⟨y,h,_,rfl⟩|⟨c,k,s,_,rfl⟩
  · exact mem_union_right _ (mem_image_of_mem _ (r.inX h))
  exact mem_union_left _ (r.whereX s)

theorem tail (a : l.arrow m i j) : i ∉ l.pinset m := by
  intro b
  rcases a with ⟨y,h,rfl,_⟩|⟨c,k,s,u,_⟩
  · rcases mem_union.mp b with z|z
    · exact r.privateSlot (Selector.right h) (Selector.left z)
    obtain ⟨x,n,t⟩ := mem_image.mp z
    exact disjoint_left.mp r.disjoint n (r.inj t ▸ h)
  rcases mem_union.mp b with z|z
  · rcases r.hooked s u with k|k
    · exact r.not_source (Selector.left z) k
    exact disjoint_left.mp r.disjoint z k
  obtain ⟨x,n,rfl⟩ := mem_image.mp z
  exact r.below (Selector.left n) (r.hookOrdinary s u)

theorem one_way (a : l.arrow m i j) : ¬l.arrow m j i :=
  fun b => r.tail a (r.aim b)

theorem target (h : j ∈ l.ordinary) (a : l.arrow m i j) : l.hook j := by
  rcases a with ⟨y,w,_,rfl⟩|⟨c,k,s,u,rfl⟩
  · exact False.elim (r.below (Selector.left (r.inX w)) h)
  exact hookNeeds s u

theorem to_step (s : l.Stage c k) : l.arrow m i (l.atStep c k) ↔ l.link c k i := by
  refine ⟨fun a => ?_,fun u => .inr ⟨_,_,s,u,rfl⟩⟩
  rcases a with ⟨y,h,_,e⟩|⟨b,j,t,u,e⟩
  · exact False.elim (r.privateSlot (Selector.left (r.inX h))
      (e ▸ Selector.left (r.whereX s)))
  obtain ⟨rfl,rfl⟩ := r.apartX s t e
  exact u

theorem from_exit (w : y ∈ l.q.Y) : l.arrow m (m y) j ↔ j = m (l.q.head y) := by
  refine ⟨fun a => ?_,fun e => .inl ⟨y,w,rfl,e⟩⟩
  rcases a with ⟨x,_,e,h⟩|⟨c,k,s,u,_⟩
  · rw [r.inj e]; exact h
  exact False.elim (r.below (Selector.right w) (r.hookOrdinary s u))

theorem not_to_exit (w : y ∈ l.q.Y) : ¬l.arrow m i (m y) := by
  intro a
  rcases mem_union.mp (r.aim a) with b|b
  · exact r.privateSlot (Selector.right w) (Selector.left b)
  obtain ⟨x,k,e⟩ := mem_image.mp b
  exact disjoint_left.mp r.disjoint k (r.inj e ▸ w)

theorem to_entrance (w : x ∈ l.q.X) (a : l.arrow m i (m x)) :
    ∃ y ∈ l.q.Y, l.q.head y = x ∧ i = m y := by
  rcases a with ⟨y,h,k,e⟩|⟨c,k,s,_,e⟩
  · exact ⟨_,h,(r.inj e).symm,k⟩
  exact False.elim (r.privateSlot (Selector.left w) (by rw [e]; exact Selector.left (r.whereX s)))

end Pins

end
end FastLDMI.Blocking.Ladder
