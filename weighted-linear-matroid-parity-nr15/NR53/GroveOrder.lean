import NR53.Grove

/-! Order the two accounting vertices of each class. A proper subclass precedes both of its containing class's vertices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I} 
  {u v w : K × Bool} {h : Grove M A B b}

section

def rank (M : Finset I) (B : K → Finset I) (b : K → Bool) (u : K × Bool) :=
  2 * height M B b u.1 + if u.2 then 1 else 0

def below (M : Finset I) (B : K → Finset I) (b : K → Bool) (u v : K × Bool) :=
  B u.1 ⊆ B v.1 ∧ rank M B b u ≤ rank M B b v

theorem below_trans (l : below M B b u v) (r : below M B b v w) : below M B b u w :=
  ⟨l.1.trans r.1,l.2.trans r.2⟩

theorem below_refl (u : K × Bool) : below M B b u u := ⟨Subset.rfl,le_rfl⟩

theorem strict (l : prior M B b u.1 v.1) : rank M B b u < rank M B b v := by
  unfold rank
  have := l.2
  split <;> split <;> omega

theorem below_of (l : prior M B b u.1 v.1) : below M B b u v := ⟨l.1,(strict l).le⟩

variable (h : Grove M A B b)
include h

theorem ordered (l : i ∈ B u.1) (r : i ∈ B v.1) : below M B b u v ∨ below M B b v u := by
  rcases h.compare' l r with e|g|g
  · rcases le_total (rank M B b u) (rank M B b v) with t|t
    · exact .inl ⟨by rw [e],t⟩
    exact .inr ⟨by rw [e],t⟩
  · exact .inl (below_of g)
  exact .inr (below_of g)

theorem split_order (e : below M B b u v) :
    u = v ∨ (u.1 = v.1 ∧ u.2 = false ∧ v.2 = true) ∨ prior M B b u.1 v.1 := by
  obtain ⟨i,t⟩ := h.pos u.1
  have m := (mem_inter.mp t).1
  rcases h.compare' m (e.1 m) with s|s|s
  · obtain ⟨a,j⟩ := u
    obtain ⟨c,k⟩ := v
    have t := e.2
    cases j <;> cases k <;> simp [rank] at t ⊢ <;> simp_all
  · exact .inr (.inr s)
  exact (not_lt_of_ge e.2 (strict s)).elim

theorem asymmetric (e : below M B b u v) (f : below M B b v u) : u = v := by
  rcases h.split_order e with p|⟨a,k,t⟩|p
  · exact p
  · have r := f.2
    simp [rank,a,k,t] at r
  exact (not_lt_of_ge f.2 (strict p)).elim

end

/-! A choice of distinguished positive child with a local criterion. Children too large to be light must be inside it. -/
section

def Picks (M : Finset I) (B : K → Finset I) (b : K → Bool) (x : K) : Option K → Prop
  | none => ∀ y, prior M B b y x → (B y ∩ M).card * 2 ≤ (B x ∩ M).card
  | some y => prior M B b y x ∧ ∀ z, prior M B b z x →
      z = y ∨ prior M B b z y ∨
      (Disjoint (B z) (B y) ∧ (B z ∩ M).card * 2 ≤ (B x ∩ M).card)

def direct (M : Finset I) (B : K → Finset I) (b : K → Bool) (x y : K) :=
  prior M B b x y ∧ ¬∃ z, prior M B b x z ∧ prior M B b z y

theorem no_larger (r : height M B b z ≤ height M B b y) : 
    (B z ∩ M).card ≤ (B y ∩ M).card := by
  unfold height score at r
  split at r <;> split at r <;> omega

theorem half (t : B z ⊆ B x) (u : B y ⊆ B x) (a : Disjoint (B z) (B y))
    (c : (B z ∩ M).card ≤ (B y ∩ M).card) : (B z ∩ M).card * 2 ≤ (B x ∩ M).card := by
  have d : Disjoint (B z ∩ M) (B y ∩ M) := a.mono inter_subset_left inter_subset_left
  have w := card_le_card (show (B z ∩ M) ∪ (B y ∩ M) ⊆ B x ∩ M from
    union_subset (inter_subset_inter_right t) (inter_subset_inter_right u))
  rw [card_union_of_disjoint d] at w
  omega

variable (h : Grove M A B b)
include h

theorem pick (t : prior M B b y x)
    (m : ∀ z, prior M B b z x → height M B b z ≤ height M B b y) :
    Picks M B b x (some y) := by
  refine ⟨t,fun z d => ?_⟩
  by_cases a : Disjoint (B z) (B y)
  · exact .inr (.inr ⟨a,half d.1 t.1 a (no_larger (m z d))⟩)
  obtain ⟨i,v,w⟩ := not_disjoint_iff.mp a
  rcases h.compare' v w with e|e|e
  · exact .inl e
  · exact .inr (.inl e)
  exact (not_lt_of_ge (m z d) e.2).elim

theorem choose (x : K) : ∃ y, Picks M B b x y := by
  let s := univ.filter (fun z => prior M B b z x)
  have e (z : K) : z ∈ s ↔ prior M B b z x := by simp [s]
  by_cases t : s.Nonempty
  · obtain ⟨y,d,r⟩ := exists_max_image s (height M B b) t
    exact ⟨_,h.pick ((e _).mp d) (fun z a => r z ((e _).mpr a))⟩
  exact ⟨none,fun z a => (t ⟨z,(e _).mpr a⟩).elim⟩

end

end Grove

end NR53.Packing
