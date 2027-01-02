import NR15.Root.FeedDirect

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

def Named (x : Sheet F) (D : Finset ℕ) (J : Net.Plan) :=
  ∀ u ∈ J, u.1 ∈ x.named ∪ D ∧ u.2 ∈ x.named ∪ D

inductive Printed (X D : Finset ℕ) : Sheet F → Net.Plan → Sheet F → Log F → Prop where
  | endAt {x : Sheet F} (g : Good X x) : Printed X D x [] x []
  | step {x y z : Sheet F} {i j J L M}
      (f : Feed X D x i j y L) (t : Printed X D y J z M) :
      Printed X D x ((i,j)::J) z (raises {i} L ++ M)

theorem Induction.all {E : Property F} (w₀ : Induction X E)
    (g : Good X x) (m : Named x D J) : ∃ y L, Printed X D x J y L := by
  induction J generalizing x with
  | nil => exact ⟨_,_,.endAt g⟩
  | cons u J ih =>
    obtain ⟨a,b⟩ := m _ List.mem_cons_self
    obtain ⟨y,L,p⟩ := w₀.feed g a b
    have t := union_subset_union p.ext.sub (Subset.refl D)
    obtain ⟨z,M,q⟩ := ih p.good (fun v h => (m v (.tail _ h)).imp (fun a => t a) (fun b => t b))
    exact ⟨_,_,.step p q⟩

theorem all (g : Good X x) (m : Named x D J) : ∃ y L, Printed X D x J y L := by
  have w : Induction X (fun (_ : Sheet F) _ _ _ _ => True) := by
    constructor <;> intros <;> trivial
  exact w.all g m

variable (p₀ : Printed X D x J y L)
include p₀

theorem Printed.change : Extends x y ∧ Good X y := by
  induction p₀ with
  | endAt g => exact ⟨.refl _,g⟩
  | step f _ ih => exact ⟨f.ext.trans ih.1,ih.2⟩

theorem Printed.cost :
    y.potential + L.length ≤ x.potential ∧
    y.lead.card + (y.free - x.free) ≤ x.lead.card ∧
    y.account + y.lights L ≤ x.account ∧ Known y.named L := by
  induction p₀ with
  | endAt g => simp [Known]
  | @step x v y i j J L M f t ih =>
    obtain ⟨b,c,d,w⟩ := ih
    have e := t.change.1
    have u := f.budget
    have l := f.labels
    have z := f.paid
    rw [List.length_append,length_raise,lights_append,lights_raise,e.lights f.declared]
    exact ⟨by omega,by omega,by omega,((f.declared.sup e.sub).raise _).append w⟩

theorem Printed.run {R' V' : Finset ℕ} (p : Pruning R V R' V' A)
    (a : ∀ i ∈ D, ∀ l ∈ R', l ≠ 1 → A i l = 0)
    (m : y.named ⊆ N) (t : Fits y A)
    (g : Registry R' V' X (keep D A) N A x.link) (d : keep D A = keep x.live A) :
    Net.Run R V A η (J.map (Net.actual A η)) ((award A L).map (Net.support η)) := by
  induction p₀ with
  | endAt _ => exact .stop
  | @step x v y i j J L M f q ih =>
    have e := q.change.1
    have b := f.line _ _ _ A (e.sub.trans m) (e.fits t) a g d
    rw [List.map_cons]
    cases h : award A L with
    | none =>
      obtain ⟨w,u,r⟩ := b.lost h
      rw [award_right (show award A (raises {i} L) = none by rw [award_raise,h]; rfl)]
      exact .fail (p.fail w) (ih m t r u)
    | some P =>
      rw [award_left (show award A (raises {i} L) = some (P ∪ {i}) by rw [award_raise,h]; rfl),
        Option.map_some]
      have z : Net.support η (P ∪ {i}) = Net.support η P ∪ η i := by
        ext j
        simp [Net.support]
        grind
      rw [z]
      exact .pass (p.best (b.won h))

end Sheet
end Symbol
end NR15.Root.Flag
