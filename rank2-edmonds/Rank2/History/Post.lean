import Rank2.History.Renew

/-! Return a fresh handle for the answer. An inactive key can be
carried for at most one stripe. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}

def grow (a : Shelf m k) (t : Handle m) (S : Area m) :=
  a.extend (a.home t) (piece t S)

def post (a : Shelf m k) (t : Handle m) (S : Area m) (Y : Archive k) :=
  (a.renew t S Y).grow t S

def child (a : Shelf m k) (t : Handle m) (S : Area m) :=
  if t.hops + 1 = k then ⟨a.size,0,∅,(a.proposed t S).area⟩
  else (⟨t.key,t.hops+1,piece t S,(a.proposed t S).area⟩ : Handle m)

@[simp] theorem past (a : Shelf m k) (t : Handle m) (S : Area m) :
    (a.child t S).past = (a.proposed t S).area := by rw [child]; split <;> rfl

theorem Progress.key (hg : a.Progress a' t Y) (hr : a.Ready t S) : t.key < a'.size :=
  hr.ok.key.trans_le hg.grows.size

theorem Progress.valid_next (hg : a.Progress a' t Y) (hr : a.Ready t S) :
    (a'.grow t S).Valid :=
  hg.valid.extend (hg.valid.base _ (hg.key hr)) (hg.valid.known _ (hg.key hr)) hr.size

theorem Progress.succ (hg : a.Progress a' t Y) (hr : a.Ready t S) (hn : a.Well n t)
    (he : t.hops + 1 ≠ k) : (a'.grow t S).Well (n+1) (a.child t S) := by
  apply (Valid.grow a' (a'.home t) (piece t S)).keep
  rw [child,ite_eq_right he]
  have ht := hg.grows.keep hn
  refine ⟨hg.key hr,?_,hg.charged,?_,?_,?_⟩
  · exact lt_of_le_of_ne ht.less he
  · exact (Nat.add_assoc _ _ _).ge.trans (Nat.add_le_add_right ht.depth 1)
  · rw [Nat.mul_succ]
    exact union_size ht.small hr.packet
  · change (a.proposed t S).area ⊆ a'.room t.key ∪ piece t S
    rw [hr.larger.2]
    exact Finset.union_subset_union (hg.grows.more _ hn.key) (Finset.Subset.refl _)

theorem Progress.cross (hg : a.Progress a' t Y) (hr : a.Ready t S) (hn : a.Well n t)
    (he : t.hops + 1 = k) : (a'.grow t S).Well (n+1) (a.child t S) := by
  have hi := hg.key hr
  have ht := hg.grows.keep hn
  have hy : a'.active t.key :=
    le_antisymm (hg.valid.visits _ hi) (he ▸ hg.charged)
  have hl : a'.home t = t.key := (hg.valid.direct _ hi hy).1
  rw [child,ite_eq_left he,hg.same.symm,grow,hl]
  refine ⟨Nat.lt_succ_self _,hg.valid.positive,Nat.zero_le _,?_,by simp,?_⟩
  · change ((a'.extend t.key (piece t S)).item a'.size).level*k + 0 ≤ n+1
    rw [born,add_zero]
    change ((a'.item t.key).level+1)*k ≤ _
    rw [Nat.succ_mul]
    have := ht.depth
    omega
  · change (a.proposed t S).area ⊆ (a'.extend t.key (piece t S)).room a'.size ∪ ∅
    rw [Finset.union_empty,room,born,hr.larger.2]
    have h₀ := hg.grows.more _ hn.key
    rw [hg.valid.room_eq hi hy] at h₀
    exact Finset.union_subset_union h₀ (Finset.Subset.refl _)

structure Posted (a a' : Shelf m k) (t t' : Handle m) (S : Area m) (Y : Archive k) : Prop where
  valid : a'.Valid
  grows : a.Grows a'
  size : a'.size = a.size + 1
  stays : ∀ n, a.Well n t → a'.Well (n+1) t'
  keeps : t.past ∪ S ⊆ t'.past
  cost : a'.reserve + a.drop t Y ≤ a.reserve + rate k

theorem Ready.posted (hr : a.Ready t S) (hy : Y.potential ≤ (a.old t).mem.potential) :
    a.Posted (a.post t S Y) t (a.child t S) S Y := by
  have hg := hr.progress hy
  refine ⟨hg.valid_next hr,hg.grows.trans (Valid.grow ..),
    congrArg (· + 1) hg.same,?_,by rw [past]; exact hr.keeps,?_⟩
  · intro n hn
    by_cases he : t.hops + 1 = k
    · exact hg.cross hr hn he
    · exact hg.succ hr hn he
  · rw [post,grow,hg.valid.extended]; exact hg.cost
end Shelf
end Rank2.Local.History
