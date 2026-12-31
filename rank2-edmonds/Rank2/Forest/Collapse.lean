import Rank2.Forest.Potential
import Rank2.Forest.Atlas

/-! Turning partitions before and after a batch into the finite
contraction used by the potential proof. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Charge

variable {I J : Type} {m : ℕ} {F : Atlas m I} {G : Atlas m J}

structure Covers (F : Atlas m I) : Prop where
  inside : ∀ i, Inside (F.set i) F.active
  cover : ∀ v, F.active v = true → ∃ i, F.set i v = true
  apart : ∀ i j, i ≠ j → Apart (F.set i) (F.set j)

theorem covers_of_valid {K H : Type} [Field K] {C : Internal.Mid m K} {b : Internal.Right m K}
    {R : Matrix (Line m) H K} (h : F.Valid C b R) : Covers F :=
  ⟨h.inside,h.cover,h.apart⟩

theorem Covers.unique (h : Covers F) {i j : I} {v : Fin m}
    (hi : F.set i v = true) (hj : F.set j v = true) : i = j := by
  by_contra he
  rw [h.apart i j he _ hi] at hj
  contradiction

def Covers.owner (h : Covers F) (v : Fin m) (hv : F.active v = true) :=
  (h.cover v hv).choose

theorem Covers.owner_mem (h : Covers F) (v : Fin m) (hv : F.active v = true) :
    F.set (h.owner v hv) v = true := (h.cover v hv).choose_spec

abbrev Added (D D' : Support m) := {v // D v = false ∧ D' v = true}

structure Carries (F : Atlas m I) (G : Atlas m J) (f : I → J) : Prop where
  old : Covers F
  new : Covers G
  move : ∀ i, Inside (F.set i) (G.set (f i))

variable {f : I → J}

namespace Carries

theorem monotone (h : Carries F G f) : Inside F.active G.active := by
  intro v hv
  obtain ⟨i,hi⟩ := h.old.cover v hv
  exact h.new.inside _ _ (h.move i _ hi)

/-- Add newly active singleton children explicitly. -/
def collapse (h : Carries F G f) : I ⊕ Added F.active G.active → J
  | .inl i => f i
  | .inr v => h.new.owner v.val v.property.2

theorem child_of (h : Carries F G f) {j : J} {v : Fin m}
    (hv : G.set j v = true) :
    ∃ k, h.collapse k = j ∧
      match k with
      | .inl i => F.set i v = true
      | .inr w => w.val = v := by
  cases he : F.active v
  · let u : Added F.active G.active := ⟨v,he,h.new.inside j v hv⟩
    exact ⟨.inr u,h.new.unique (h.new.owner_mem v u.property.2) hv,rfl⟩
  · obtain ⟨i,hi⟩ := h.old.cover v he
    exact ⟨.inl i,h.new.unique (h.move i v hi) hv,hi⟩

theorem onto (h : Carries F G f) : Function.Surjective h.collapse := by
  intro j
  obtain ⟨k,hk,_⟩ := h.child_of (G.tree j).mem
  exact ⟨k,hk⟩

theorem single (h : Carries F G f) {i : I}
    (he : ∀ k, h.collapse k = h.collapse (.inl i) → k = .inl i) :
    F.set i = G.set (f i) := by
  funext v
  have e : G.set (f i) v = true → F.set i v = true := by
    intro hv
    obtain ⟨k,hk,hm⟩ := h.child_of hv
    rw [he k hk] at hm
    exact hm
  exact Bool.eq_iff_iff.mpr ⟨h.move i v,e⟩

theorem contract (h : Carries F G f) (jobs : I → Bool)
    (hj : ∀ i, jobs i = true → F.selected i = true)
    (keep : ∀ i, F.set i = G.set (f i) → G.selected (f i) = true →
      F.selected i = true ∧ jobs i = false) :
    Contract h.collapse F.selected G.selected jobs :=
  ⟨h.onto,hj,fun i he => keep i (h.single he)⟩

end Carries

theorem active_change {D E : Support m} (h : Inside D E) :
    count E = count D + Fintype.card (Added D E) := by
  unfold Added
  rw [count,count,Fintype.card_subtype,Finset.card_filter,Finset.card_filter,
    Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases he : D i
  · simp
  · simp [h _ he]

theorem count_le (D : Support m) : count D ≤ m :=
  (Finset.card_filter_le _ _).trans (by simp)

variable [Fintype I] [Fintype J]

theorem Covers.bound (h : Covers F) : Fintype.card I ≤ count F.active := by
  rw [count,← Fintype.card_subtype]
  let g : I → {v // F.active v = true} := fun i =>
    ⟨(F.tree i).root,h.inside i _ (F.tree i).mem⟩
  apply Fintype.card_le_of_injective g
  intro i j he
  have hi := (F.tree i).mem
  have e : (F.tree i).root = (F.tree j).root := congrArg Subtype.val he
  rw [e] at hi
  exact h.unique hi (F.tree j).mem

def Covers.counts (h : Covers F) (frozen : Support m) : Counts m where
  active := count F.active
  trees := Fintype.card I
  candidates := number F.selected
  locked := count frozen
  act_le := count_le _
  tree_le := h.bound
  cand_le := number_le _
  lock_le := count_le _

theorem Carries.progress (h : Carries F G f) (jobs : I → Bool)
    (hj : ∀ i, jobs i = true → F.selected i = true)
    (keep : ∀ i, F.set i = G.set (f i) → G.selected (f i) = true →
      F.selected i = true ∧ jobs i = false)
    {frozen frozen' : Support m} {bans : ℕ} (hb : count frozen + bans ≤ count frozen') :
    Transition (h.old.counts frozen) (h.new.counts frozen')
      (Fintype.card (Added F.active G.active))
      (Fintype.card I + Fintype.card (Added F.active G.active) - Fintype.card J)
      (number jobs) bans :=
  (h.contract jobs hj keep).transition (active_change h.monotone) hb rfl rfl rfl rfl

end Rank2.Forest.Charge
