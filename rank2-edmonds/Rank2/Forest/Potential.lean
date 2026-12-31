import Rank2.Forest.Counting

/-!
# Amortization in one fixed-rank phase

A tree receives a unit and a candidate receives a second unit. After
contracting a forest, a new tree with two children can pay both units
from their first units alone. Only a tree having exactly one child needs
its child's candidate unit. This includes all external revivals.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Charge

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

def unit (b : Bool) : ℕ := if b then 1 else 0

def number (p : I → Bool) := (Finset.univ.filter fun i => p i).card

theorem sum_unit (p : I → Bool) : ∑ i, unit (p i) = number p := by
  rw [number,Finset.card_filter]
  rfl

theorem unit_le (b : Bool) : unit b ≤ 1 := by cases b <;> decide

theorem number_le (p : I → Bool) : number p ≤ Fintype.card I :=
  Finset.card_filter_le _ _

/-- This local inequality permits arbitrary many children. -/
theorem one_parent (s : Finset I) (w : I → ℕ) (hw : ∀ i, 1 ≤ w i) (nonempty : s.Nonempty)
    (active : Bool) (survive : ∀ i, i ∈ s → (∀ j ∈ s, j = i) → active = true → 2 ≤ w i) :
    1 + unit active ≤ ∑ i ∈ s, w i := by
  classical
  obtain ⟨i,hi⟩ := nonempty
  by_cases h : ∀ j ∈ s, j = i
  · have he : s = {i} := Finset.ext fun j => by
      rw [Finset.mem_singleton]
      exact ⟨h j,fun hj => hj.symm ▸ hi⟩
    rw [he,Finset.sum_singleton]
    cases ha : active
    · exact hw i
    · exact survive i hi h ha
  · push Not at h
    obtain ⟨j,hj,hne⟩ := h
    have hcard : 2 ≤ s.card := by
      exact Finset.one_lt_card.mpr ⟨j,hj,i,hi,hne⟩
    calc
      _ ≤ s.card := by have := unit_le active; omega
      _ = ∑ _i ∈ s, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hw i

theorem contraction (f : I → J) (surj : Function.Surjective f) (w : I → ℕ)
    (hw : ∀ i, 1 ≤ w i) (selected : J → Bool)
    (survive : ∀ i, (∀ j, f j = f i → j = i) → selected (f i) = true → 2 ≤ w i) :
    Fintype.card J + number selected ≤ ∑ i, w i := by
  classical
  calc
    _ = ∑ j, (1 + unit (selected j)) := by
      rw [Finset.sum_add_distrib,sum_unit]
      simp
    _ ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), w i := by
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨i,hi⟩ := surj j
      refine one_parent _ _ hw ⟨i,by simp [hi]⟩ _ ?_
      intro k hk h e
      have hkj := (Finset.mem_filter.mp hk).2
      exact survive k (fun l hl => h l (by simp [hl,hkj])) (hkj.symm ▸ e)
    _ = _ := Finset.sum_fiberwise _ f _

/-- Newly active vertices are temporarily added as singleton children.
A processed candidate with no merge must cease being a candidate.
This is the only condition on the new selected flags. -/
structure Contract (f : I ⊕ H → J) (old : I → Bool) (new : J → Bool)
    (processed : I → Bool) : Prop where
  onto : Function.Surjective f
  jobs : ∀ i, processed i = true → old i = true
  single : ∀ i, (∀ k, f k = f (.inl i) → k = .inl i) →
    new (f (.inl i)) = true → old i = true ∧ processed i = false

def child (old processed : I → Bool) : I ⊕ H → ℕ
  | .inl i => 1 + unit (old i && !processed i)
  | .inr _ => 2

variable {f : I ⊕ H → J} {old : I → Bool} {new : J → Bool} {processed : I → Bool}

theorem Contract.weight (h : Contract f old new processed) :
    Fintype.card J + number new + number processed ≤
      Fintype.card I + number old + 2*Fintype.card H := by
  have h₁ : ∀ i : I ⊕ H, 1 ≤ child old processed i := by
    rintro (i|i) <;> simp [child]
  have h₂ : ∀ i, (∀ j, f j = f i → j = i) → new (f i) = true →
      2 ≤ child old processed i := by
    rintro (i|i) he hn
    · obtain ⟨ho,hp⟩ := h.single i he hn
      simp [child,ho,hp,unit]
    · exact le_rfl
  have he (i : I) :
      child (H := H) old processed (.inl i) + unit (processed i) = 1 + unit (old i) := by
    cases p : processed i
    · simp [child,p,unit]
    · simp [child,p,h.jobs _ p,unit]
  have hc := contraction f h.onto (child old processed) h₁ new h₂
  rw [Fintype.sum_sum_type] at hc
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_unit,sum_unit] at hh
  have he' : (∑ j : H, child old processed (Sum.inr j)) = 2*Fintype.card H := by
    simp [child,Nat.mul_comm]
  rw [he'] at hc
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hh
  omega

theorem Contract.size (h : Contract f old new processed) :
    Fintype.card J ≤ Fintype.card I + Fintype.card H := by
  simpa only [Fintype.card_sum] using Fintype.card_le_of_surjective _ h.onto

/-- Counts at a fixed-rank boundary. -/
structure Counts (m : ℕ) where
  active : ℕ
  trees : ℕ
  candidates : ℕ
  locked : ℕ
  act_le : active ≤ m
  tree_le : trees ≤ active
  cand_le : candidates ≤ trees
  lock_le : locked ≤ m

variable {m : ℕ}

def potential (A : Counts m) := 4*(m-A.active) + 2*A.trees + A.candidates + (m-A.locked)

theorem potential_le (A : Counts m) : potential A ≤ 5*m := by
  unfold potential
  have := A.act_le
  have := A.tree_le
  have := A.cand_le
  omega

structure Transition (A B : Counts m) (starts merges jobs bans : ℕ) : Prop where
  active : B.active = A.active + starts
  trees : B.trees + merges = A.trees + starts
  cost : B.trees + B.candidates + jobs ≤ A.trees + A.candidates + 2*starts
  locked : A.locked + bans ≤ B.locked

variable {A B : Counts m} {starts merges jobs bans : ℕ}

theorem Transition.credit (h : Transition A B starts merges jobs bans) :
    potential B + starts + merges + jobs + bans ≤ potential A := by
  have := B.act_le
  have := B.lock_le
  obtain ⟨he,hf,hg,hh⟩ := h
  unfold potential
  omega

theorem Contract.transition (h : Contract f old new processed)
    (ha : B.active = A.active + Fintype.card H) (hl : A.locked + bans ≤ B.locked)
    (hi : A.trees = Fintype.card I) (hj : B.trees = Fintype.card J)
    (ho : A.candidates = number old) (hn : B.candidates = number new) :
    Transition A B (Fintype.card H)
      (Fintype.card I + Fintype.card H - Fintype.card J) (number processed) bans := by
  refine ⟨ha,?_,?_,hl⟩
  · rw [hi,hj,Nat.add_sub_of_le h.size]
  · rw [hi,hj,ho,hn]
    exact h.weight

end Rank2.Forest.Charge
