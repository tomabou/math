import NR53.ReserveAdmitCost

/-! A work list contains individual axes. A newly permitted axis either appears by itself, or belongs to a part that became wide and has a representative in the list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}

section

def Includes (d e : Ids) := ∀ j, occurs d j → occurs e j

theorem Includes.refl (d : Ids) : Includes d d := fun _ h => h
theorem Includes.trans (v : Includes d₁ d₂) (w : Includes d₂ d₃) : Includes d₁ d₃ :=
  fun _ h => w _ (v _ h)
theorem Includes.push (i : ℕ) (d : Ids) : Includes d (pushId i d) :=
  fun _ h => occurs_push.mpr (.inl h)

def mentioned (R : Hubs D H) (d : Ids) (k : H) :=
  ∃ i : Fin n, occurs d i.val ∧ R.ofAxis i = k

structure Released (R : Hubs D H) (M N : Table F H (Fin n)) (d e : Ids) : Prop where
  keep : Includes d e
  wide : ∀ k, (M k).wide → (N k).wide
  each : ∀ i, R.permits N i → ¬R.permits M i →
    occurs e i.val ∨ (¬(M (R.ofAxis i)).wide ∧ (N (R.ofAxis i)).wide ∧
      mentioned R e (R.ofAxis i))

theorem mentioned.more (v : mentioned R d₁ g₀) (e : Includes d₁ d₂) :
    mentioned R d₂ g₀ := by
  obtain ⟨i,h,y⟩ := v
  exact ⟨i,e _ h,y⟩

namespace Released

theorem static (e : Includes d₁ d₂) : Released R M M d₁ d₂ :=
  ⟨e,fun _ h => h,fun _ h g => False.elim (g h)⟩

theorem trans (r : Released R M N d₁ d₂) (s : Released R N O d₂ d₃) :
    Released R M O d₁ d₃ := by
  refine ⟨r.keep.trans s.keep,fun k => s.wide k ∘ r.wide k,?_⟩
  intro i h u
  by_cases e : R.permits N i
  · rcases r.each i e u with f|⟨a,b,c⟩
    · exact .inl (s.keep _ f)
    exact .inr ⟨a,s.wide _ b,c.more s.keep⟩
  rcases s.each i h e with f|⟨a,b,c⟩
  · exact .inl f
  exact .inr ⟨mt (r.wide _) a,b,c⟩

end Released

end

/-! Attach the endpoint and its current passive name. One pair of entries per list occurrence, with no uniqueness assumption. -/
def jot (z : Office F) (k : ℕ) (d : Ids) (i : ℕ) : Ids :=
  pushId (card z k i).1 (pushId i d)

def notes (z : Office F) (k : ℕ) (d e : Ids) :=
  NR53.Tape.fold (fun a j => jot z k a (j-1)) e d

theorem jot_size : (jot z₀ k d₁ i).1 = d₁.1 + 2 := rfl

theorem jot_more (i : ℕ) : Includes d₁ (jot z₀ k d₁ i) :=
  (Includes.push _ _).trans (Includes.push _ _)

theorem jot_has : occurs (jot z₀ k d₁ i) i ∧ occurs (jot z₀ k d₁ i) (card z₀ k i).1 :=
  ⟨occurs_push.mpr (.inl (occurs_push.mpr (.inr rfl))),occurs_push.mpr (.inr rfl)⟩

theorem notes_spec (z : Office F) (k : ℕ) (d e : Ids) :
    (notes z k d e).1 = e.1 + 2*d.1 ∧ Includes e (notes z k d e) ∧
      ∀ j, occurs d j → occurs (notes z k d e) (j-1) ∧
        occurs (notes z k d e) (card z k (j-1)).1 := by
  obtain ⟨n,f⟩ := d
  induction n with
  | zero =>
    refine ⟨rfl,Includes.refl _,?_⟩
    rintro j ⟨i,l,_⟩
    exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    obtain ⟨u,b,t⟩ := ih
    let q := notes z k (n,f) e
    change (jot z k q (f n-1)).1 = e.1+2*(n+1) ∧ Includes e (jot z k q (f n-1)) ∧
      ∀ j, (∃ i < n+1, f i = j) → occurs (jot z k q (f n-1)) (j-1) ∧
        occurs (jot z k q (f n-1)) (card z k (j-1)).1
    refine ⟨?_,b.trans (jot_more _),?_⟩
    · change q.1 = e.1+2*n at u;rw [jot_size,u];omega
    intro j h
    rcases Nat.exists_lt_succ_right.mp h with l|l
    · exact ⟨jot_more _ _ (t _ l).1,jot_more _ _ (t _ l).2⟩
    rw [← l];exact jot_has

end NR53.Reserve
