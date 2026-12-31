import Rank2.Large.Phase

/-! From a DFS path in a fixed exchange graph to a legal sequence of
basis exchanges. All later rows lie above the current pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

open Finset
variable {E I K : Type} [Field K] [DecidableEq I] [Fintype I] {n d : ℕ}
  {A : Matrix I E K} {o : Owner n I E}
  {X : Matrix (Slot n I) E K} {x y : E} {j k : Slot n I}
  {S D : Finset E} {l : E → ℕ} {p : Slot n I → ℕ}

abbrev Route (n : ℕ) (I E : Type) := List (E × Slot n I)

inductive Trail (l : E → ℕ) (p : Slot n I → ℕ) (D : Finset E)
    (o : Owner n I E) (X : Matrix (Slot n I) E K) : E → Route n I E → Prop where
  | last {x : E} {j : Slot n I} (e : Edge l p D o X x j) (h : o j = none) :
      Trail l p D o X x [(x,j)]
  | step {x : E} {j : Slot n I} {y : E} {t : Route n I E} (e : Edge l p D o X x j) (h : o j = some y)
      (r : Trail l p D o X y t) :
      Trail l p D o X x ((x,j)::t)

variable {t : Route n I E}

theorem Trail.alive (h : Phase A S l d p D o X) (r : Trail l p D o X x t) :
    x ∉ D := by
  intro hd
  cases r with
  | last e _ => exact h.blocked _ hd _ e
  | step e _ _ => exact h.blocked _ hd _ e

theorem Trail.distance (h : Phase A S l d p D o X) (r : Trail l p D o X x t) :
    t.length + l x = d := by
  induction r with
  | last e he => simp; have := e.tight; have := h.blank _ he; omega
  | step e he _ ih => simp; have := e.tight; have := (e.dest.real he).1; omega

theorem Trail.above (h : Phase A S l d p D o X) (ht : p j = l x + 1)
    (r : Trail l p D o X y t) (hy : p j ≤ l y) :
    Trail l p D (enter o j x) (pivot X j x) y t := by
  have lift : ∀ z u, p j ≤ l z → Edge l p D o X z u →
      Edge l p D (enter o j x) (pivot X j x) z u ∧ enter o j x u = o u := by
    intro z u hz e
    have hu : p j < p u := by have := e.tight; omega
    have hn : u ≠ j := by rintro rfl; omega
    have he : enter o j x u = o u := by simp [enter,hn]
    refine ⟨⟨e.tight,by rw [pivot_above h ht hu]; exact e.nz,?_⟩,he⟩
    simpa [Open,he] using e.dest
  induction r with
  | last e he =>
    obtain ⟨e',h'⟩ := lift _ _ hy e
    exact .last e' (h'.trans he)
  | step e he _ ih =>
    obtain ⟨e',h'⟩ := lift _ _ hy e
    exact .step e' (h'.trans he) (ih (by have := e.tight; have := (e.dest.real he).1; omega))

def place (o : Owner n I E) : Route n I E → Owner n I E
  | [] => o
  | (x,j)::r => place (enter o j x) r

def revise (X : Matrix (Slot n I) E K) : Route n I E → Matrix (Slot n I) E K
  | [] => X
  | (x,j)::r => revise (pivot X j x) r

def fixed (l : E → ℕ) (p : Slot n I → ℕ) (d : ℕ) (o : Owner n I E) :=
  univ.filter (fun j => price o l d j < p j)

theorem mark (h : Phase A S l d p D o X) (e : Edge l p D o X x j) :
    (fixed l p d (enter o j x)).card = (fixed l p d o).card + 1 := by
  have ho : price o l d j = p j := by
    unfold price
    cases he : o j with
    | none => exact (h.blank j he).symm
    | some y => exact (e.dest.real he).1
  have hn : j ∉ fixed l p d o := by simp [fixed,ho]
  have he : fixed l p d (enter o j x) = insert j (fixed l p d o) := by
    ext k
    simp only [fixed,mem_filter,mem_insert]
    by_cases hk : k = j
    · subst k
      simp [price,enter,e.tight]
    · simp [price,enter,hk]
  rw [he,card_insert_of_notMem hn]

structure Gains (A : Matrix I E K) (S : Finset E) (l : E → ℕ) (d : ℕ) (p : Slot n I → ℕ)
    (D : Finset E) (o : Owner n I E) (X : Matrix (Slot n I) E K)
    (x : E) (t : Route n I E) : Prop where
  phase : Phase A S l d p D (place o t) (revise X t)
  held : ∀ z, Held (place o t) z ↔ z = x ∨ Held o z
  fixed_eq : (fixed l p d (place o t)).card = (fixed l p d o).card + t.length

theorem Trail.gains (h : Phase A S l d p D o X) (hs : x ∈ S) (hu : ¬Held o x)
    (r : Trail l p D o X x t) : Gains A S l d p D o X x t := by
  induction t generalizing x o X with
  | nil => cases r
  | cons a t ih =>
    cases r with
    | @last _ j e he =>
      refine ⟨h.install hs hu e,?_,mark h e⟩
      intro z
      simp only [place,held_enter]
      constructor
      · rintro (rfl|⟨k,_,hk⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨k,hk⟩
      · rintro (rfl|⟨k,hk⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨k,?_,hk⟩
          rintro rfl; rw [he] at hk; cases hk
    | @step _ j y _ e he tail =>
      have ht := tail.above h e.tight (e.dest.real he).1.ge
      have hi := ih (h.install hs hu e) (h.valid.sub he) (h.valid.shed hu he) ht
      refine ⟨hi.phase,?_,?_⟩
      · intro z
        rw [place,hi.held,held_enter]
        constructor
        · rintro (rfl|rfl|⟨k,_,hk⟩)
          · exact Or.inr ⟨j,he⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k,hk⟩
        · rintro (rfl|⟨k,hk⟩)
          · exact Or.inr (Or.inl rfl)
          by_cases ha : k = j
          · subst k
            exact Or.inl (Option.some.inj (hk.symm.trans he))
          · exact Or.inr (Or.inr ⟨k,ha,hk⟩)
      · rw [place,hi.fixed_eq,mark h e,List.length_cons]
        omega

theorem Gains.size [Fintype E] [DecidableEq E] (h : Phase A S l d p D o X)
    (hg : Gains A S l d p D o X x t) (hu : ¬Held o x) :
    total (sets (place o t)) = total (sets o) + 1 := by
  have hp := hg.phase.coords.pack hg.phase.valid
  have he : used (sets (place o t)) = insert x (used (sets o)) := by
    ext z; rw [mem_insert,mem_used_sets,mem_used_sets,hg.held]
  rw [← hp.used_eq,he,card_insert_of_notMem (fun h => hu (mem_used_sets.mp h)),
    (h.coords.pack h.valid).used_eq]

end Rank2.Large.Paint
