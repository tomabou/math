import NR15.Root.FeedAll

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

structure Source (X : Finset ℕ) (x : Sheet F) (t : Tag F) : Prop where
  refs : Refer x.named t
  same : t.2.2 ≠ 0 → ∃ l ∈ normal X, x.cols t.1 l ≠ 0 ∧ x.cols t.2.1 l ≠ 0

structure Built (X : Finset ℕ) (x : Sheet F) (i : ℕ) : Prop where
  source : Source X x (x.expression i)
  early : (x.expression i).1 < i ∧ (x.expression i).2.1 < i
  values : ∀ k ∈ normal X, x.cols i k ≠ 0 →
    x.cols (x.expression i).1 k ≠ 0 ∨
      ((x.expression i).2.2 ≠ 0 ∧ x.cols (x.expression i).2.1 k ≠ 0)

structure Grows (X : Finset ℕ) (x y : Sheet F) : Prop where
  ext : Extends x y
  count : ∀ i, i ∈ y.named ↔ i ∈ x.named ∨ x.free ≤ i ∧ i < y.free
  new : ∀ i ∈ y.named, i ∉ x.named → Built X y i

def Licensed (X D : Finset ℕ) (x : Sheet F) (L : Log F) :=
  ∀ e ∈ L, Source X x e.1 ∨ (e.1.1 ∈ D ∧ e.1.2.2 = 0)

def Growth (X D : Finset ℕ) (x : Sheet F) (_ _ : ℕ) (y : Sheet F) (L : Log F) :=
  Grows X x y ∧ Licensed X D y L

theorem Source.ext (u : Source X x t) (h : Extends x y) : Source X y t := by
  refine ⟨⟨h.sub u.refs.1,h.sub u.refs.2⟩,?_⟩
  rw [h.values _ u.refs.1,h.values _ u.refs.2]
  exact u.same

theorem Built.ext (u : Built X x i) (h : Extends x y) (m : i ∈ x.named) :
    Built X y i := by
  constructor
  · rw [h.tagged _ m]; exact u.source.ext h
  · rw [h.tagged _ m]; exact u.early
  · rw [h.tagged _ m,h.values _ m,h.values _ u.source.refs.1,h.values _ u.source.refs.2]
    exact u.values

theorem Grows.refl (X : Finset ℕ) (x : Sheet F) : Grows X x x :=
  ⟨.refl _,fun _ => by grind,fun _ m n => False.elim (n m)⟩

theorem Grows.same (v : Extends x y) (a : x.named = y.named) (b : x.free = y.free) :
    Grows X x y :=
  ⟨v,fun _ => by rw [a,b]; grind,fun _ m n => False.elim (n (a.symm ▸ m))⟩

theorem Grows.trans (p : Grows X x y) (q : Grows X y z) :
    Grows X x z := by
  refine ⟨p.ext.trans q.ext,?_,?_⟩
  · intro i
    rw [q.count,p.count]
    have u := p.ext.later
    have v := q.ext.later
    grind
  intro i m n
  by_cases h : i ∈ y.named
  · exact (p.new i h n).ext q.ext h
  exact q.new _ m h

theorem Licensed.ext (p : Licensed X D x L) (h : Extends x y) : Licensed X D y L :=
  fun _ m => (p _ m).imp_left (fun u => u.ext h)
theorem Licensed.add (p : Licensed X D x L) (q : Licensed X D x M) :
    Licensed X D x (L++M) :=
  fun _ m => (List.mem_append.mp m).elim (p _) (q _)
theorem Licensed.raise (p : Licensed X D x L) (S : Finset ℕ) :
    Licensed X D x (raises S L) := by
  intro e m
  obtain ⟨v,a,rfl⟩ := List.mem_map.mp m
  exact p v a
theorem Licensed.sweep (p : Sweep F p out Z Z' L) (h : Z ⊆ D)
    (X : Finset ℕ) (x : Sheet F) : Licensed X D x L := by
  induction p with
  | stop => simp [Licensed]
  | fire m _ _ _ ih =>
    intro e a
    rcases List.mem_cons.mp a with rfl|a
    · exact .inr ⟨h m,rfl⟩
    exact ih ((erase_subset ..).trans h) _ a

end Sheet
end Symbol
end NR15.Root.Flag
