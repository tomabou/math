import NR53.ReserveDirect

/-! A saved maximum in a short list suffices to answer every hidden or unhidden request in the full list. -/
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
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}
variable {y₀ y₁ y₂ : Foyer F}
variable {rₐ r_b r_c : Mem ℕ} {bₐ : Mem Bool}

section

structure Represents (R : Hubs D H) (A : Set (Fin n)) (P : Fin n → Prop)
    (r : Mem ℕ) (d short : Ids) (f : Mem Bool) (time : Mem ℕ) : Prop where
  sub : ∀ i, occurs short i → occurs d i
  top : ∀ a, Nominee A P d f a → time a.val ≠ 0 →
    ∃ b, Nominee A P d f b ∧ R.ofAxis a = R.ofAxis b ∧
      (a = b ∨ r a.val < r b.val) ∧ time b.val ≠ 0 ∧ occurs short b.val

variable (hₐ : Implements R w₀.1.1 k v) (gₐ : Eligible A P p₀)
  (s₄ : SummaryOK R A P v r u₀ d (indirect p₀.1 Y₀) (r_b ∘ rₐ))
  (p₄ : Represents R A P r d d₁ (indirect p₀.1 Y₀) (r_b ∘ rₐ))
include hₐ gₐ s₄ p₄

theorem represented_knows (m : Mail r u₀ u₁ (sends d₁ (relayAt w₀ p₀ r Y₀ rₐ r_b u₀)))
    (o : ∀ j, (u₀.2 j).2 ≠ 0 → occurs u₀.1 j)
    (l : Nominee A P d (indirect p₀.1 Y₀) a) : Knows R r u₁ v a := by
  intro z t y q b
  by_cases j : Hidden R r u₀ a
  · exact (j.knows o t).more m
  obtain ⟨i',e',v₀',h',n₀'⟩ := s₄.maximum _ l j z ⟨t,y,q,b⟩
  obtain ⟨i,e,v₁,h₁,n₀,hit⟩ := p₄.top _ e' n₀'
  have v₀ := v₀'.trans v₁
  have h : a = i ∨ r a.val < r i.val := by
    rcases h' with rfl|u
    · exact h₁
    rcases h₁ with rfl|t
    · exact .inr u
    exact .inr (u.trans t)
  have g : ¬Hidden R r u₀ i :=
    fun b => j (b.up v₀ (h.elim (fun k => k ▸ le_rfl) le_of_lt))
  have u := m.has (e₀:=(addr R (R.ofAxis i),i.val,r_b (rₐ i.val)))
    ⟨_,hit,relay_value hₐ gₐ e g _ _⟩ n₀
  have f : Known R r u₁ i (r_b (rₐ i.val)) := u
  rcases h with rfl|h
  · obtain ⟨y₀,x⟩ := s₄.valid _ e g n₀
    exact f.early n₀ (x.min _ _ q b)
  exact f.over v₀ n₀ h _

end

/-! The same two-pass code on a smaller list verifies and completes all notifications at the original cut. -/
section
variable (hₐ : Implements R w₀.1.1 k v) (gₐ : Eligible A P p₀)

include hₐ gₐ

theorem represented_saved (f : Direct R A P v r d (directPass w₀ p₀ r Y₀ d₁) (indirect p₀.1 Y₀))
    (s : SummaryOK R A P v r (directPass w₀ p₀ r Y₀ d₁) d (indirect p₀.1 Y₀) (r_b ∘ rₐ))
    (rp : Represents R A P r d d₁ (indirect p₀.1 Y₀) (r_b ∘ rₐ))
    (e : Enlarges B A d) (z : v.Done R B) :
    Verified R A P v (notifyRank w₀ p₀ r Y₀ rₐ r_b d₁) ∧
    CompleteAt R A P r v (notifyRank w₀ p₀ r Y₀ rₐ r_b d₁) := by
  have t := (delivered r (directPass w₀ p₀ r Y₀ d₁) d₁
    (relayAt w₀ p₀ r Y₀ rₐ r_b (directPass w₀ p₀ r Y₀ d₁))).1
  refine ⟨f.verified.receives t ?_,?_⟩
  · rintro _ ⟨i,m,rfl⟩
    exact relay_sound hₐ gₐ s ⟨_,rp.sub i m,rfl⟩
  intro i g p
  rcases (e i).mp g with b|b
  · exact fun j _ _ y l => False.elim (z.2 i b j ⟨_,_,y,l⟩)
  by_cases h : indirect p₀.1 Y₀ i.val = true
  · exact represented_knows hₐ gₐ s rp t (queued_slots r d₁ (entryAt w₀ p₀ Y₀)) ⟨g,p,b,h⟩
  exact (f.here i g p b h).more t

end

end NR53.Reserve
