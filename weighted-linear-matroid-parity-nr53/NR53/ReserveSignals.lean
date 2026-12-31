import NR53.ReserveGather
import NR53.ReserveHitEvent

/-! A confirmed direction first scans its reservation list and then the filtered opposite list. Completeness is preserved even when other earlier notifications are pending. -/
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

def broadcast (w : Queue F) (p : Policy F) (r : Mem ℕ) (j : ℕ) (u : Inbox) (d : Ids) :=
  contactList w p r j 0 (contactList w p r j 1 u (w.1.2 (j+1)).1) d

def pruned (w : Queue F) (c : Config F) (s : Sides) (j : ℕ) :=
  gather (dormant w c.2.2.2) blank (sideAt s (across c j)).1

def signals (w : Queue F) (p : Policy F) (r : Mem ℕ) (j : ℕ) (u : Inbox) (s : Sides) :=
  let d := pruned w p.1 s j
  (broadcast w p r j u d.1,putSide s (across p.1 j) d)

theorem broadcast_info (m : Implements R w₀.1.1 k v) (e : Eligible A P p₀)
    (f : Verified R A P v u₀) (h : v.L.used a) (r : Mem ℕ) (d : Ids) :
    Passing R A P r v a u₀ (broadcast w₀ p₀ r a.val u₀ d)
      (fun i => nearby w₀.1.2 (a.val+1) (i+1) ∨ occurs d i) ∧
    (broadcast w₀ p₀ r a.val u₀ d).1.1 ≤ u₀.1.1+degree w₀.1.2 (a.val+1)+d.1 := by
  obtain ⟨b,l⟩ := passing m e f h r 1 (w₀.1.2 (a.val+1)).1
  obtain ⟨t,j⟩ := passing m e b.valid h r 0 d
  exact ⟨b.trans t,j.trans (Nat.add_le_add_right l _)⟩

theorem Passing.refresh (h : Passing R A P r w a u₀ u₁ f₀)
    (p : Delayed.Good E A P v) (g : CompleteAt R A P r v u₀)
    (c : Delayed.Chain R A P v w t) (y : ∀ j, w.L.used j → j = a ∨ v.L.used j)
    (l : ∀ i ∈ A, ¬(w.M (R.ofAxis i)).live → (D.B *ᵥ w.L.v a) i ≠ 0 → f₀ i.val) :
    CompleteAt R A P r w u₁ := by
  intro i k u d b z e m
  have a₀ : ¬(v.M (R.ofAxis i)).live := by
    apply mt _ d
    clear h y l d e
    induction c with
    | nil => exact id
    | step a q ih => exact (a.good p).live q _ ∘ ih
  rcases e with e|⟨j,q,rfl,rfl⟩
  · exact h.kept _ _ (g _ k u a₀ _ _ (.inl e) m)
  rcases y _ q with rfl|j'
  · exact h.heard i k u (l i k d m) m
  obtain ⟨_,b,t⟩ := c.kept j'
  exact h.kept _ _ (g _ k u a₀ _ _ (.inr ⟨j,j',t.symm,by rw [b]⟩) m)

end NR53.Reserve
