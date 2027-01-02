import NR53.ReserveGather

/-! A newly confirmed primary axis is tested against individual permitted endpoints. A successful test supplies the actual axis number and posting time. -/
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

section

def allowed (p : Policy F) (i : ℕ) :=
  decide (i < p.1.2.2.1) && p.2.2 i && !(wideAt p.1.1 i && oldAt p.1.1 i)

def Eligible (A : Set (Fin n)) (P : Fin n → Prop) (p : Policy F) :=
  ∀ j, allowed p j = true ↔ ∃ a ∈ A, ¬P a ∧ a.val = j

def contactAt (w : Queue F) (p : Policy F) (j i : ℕ) : Reserve.Event :=
  (room w.1.1 i,i,if allowed p i then score w.1.1.1.1 (unit F i) (j+1) else 0)

def contactList (w : Queue F) (p : Policy F) (r : Mem ℕ) (j l : ℕ) (u : Inbox) (d : Ids) :=
  deliver r u d (fun i => contactAt w p j (i-l))

theorem Eligible.yes (e : Eligible A P p₀) (h : a ∈ A) (d : ¬P a) :
    allowed p₀ a.val = true := (e _).mpr ⟨a,h,d,rfl⟩

variable (m₀ : Implements R w₀.1.1 k v) (e : Eligible A P p₀)
include m₀ e

theorem contact_sound (h : (contactAt w₀ p₀ j i).2.2 ≠ 0) :
    Identifies R A P v (contactAt w₀ p₀ j i) := by
  simp only [contactAt,score] at h ⊢
  split at h
  next p =>
    obtain ⟨a,b,c,rfl⟩ := (e _).mp p
    rw [Current.axis_value] at h
    split at h
    next l => exact (h rfl).elim
    next l =>
      simp only [ite_eq_left p,Current.axis_value,ite_eq_right l]
      exact ⟨a,b,c,(m₀.writes.data.hub a).symm,rfl,_,m₀.writes.notice_of h,l⟩
  exact (h rfl).elim

theorem contact_hit (h : a ∈ A) (d : ¬P a) (g : v.L.used b)
    (f : (D.B *ᵥ v.L.v b) a ≠ 0) :
    contactAt w₀ p₀ b.val a.val = (addr R (R.ofAxis a),a.val,v.order b) := by
  simp only [contactAt,room,m₀.writes.data.hub,e.yes h d,↓reduceIte,score,
    Current.axis_value,m₀.writes.read_used g,ite_eq_right f,m₀.writes.stamp_used g]
  rfl

end

/-! Propagate new contacts from a confirmed axis. The offset is one for positive reservation keys and zero for the plain list of dormant axes. -/
structure Passing (R : Hubs D H) (A : Set (Fin n)) (P : Fin n → Prop) (r : Mem ℕ)
    (v : Desk F H (Fin n)) (a : Fin n) (x y : Inbox) (f : ℕ → Prop) : Prop where
  valid : Verified R A P v y
  kept : ∀ i t, Known R r x i t → Known R r y i t
  heard : ∀ i ∈ A, ¬P i → f i.val → (D.B *ᵥ v.L.v a) i ≠ 0 → Known R r y i (v.order a)

theorem Passing.trans {f g : ℕ → Prop}
    (h : Passing R A P r v a u₀ u₁ f) (t : Passing R A P r v a u₁ u₂ g) :
    Passing R A P r v a u₀ u₂ (fun i => f i ∨ g i) :=
  ⟨t.valid,fun i u => t.kept i u ∘ h.kept i u,fun i b c p d =>
    p.elim (fun l => t.kept _ _ (h.heard i b c l d)) (fun l => t.heard i b c l d)⟩

theorem passing (m : Implements R w₀.1.1 k v) (e : Eligible A P p₀)
    (f : Verified R A P v u₀) (h : v.L.used a) (r : Mem ℕ) (l : ℕ) (d : Ids) :
    Passing R A P r v a u₀ (contactList w₀ p₀ r a.val l u₀ d)
      (fun i => occurs d (i+l)) ∧
    (contactList w₀ p₀ r a.val l u₀ d).1.1 ≤ u₀.1.1+d.1 := by
  obtain ⟨u,z⟩ := delivered r u₀ d (fun i => contactAt w₀ p₀ a.val (i-l))
  refine ⟨⟨f.receives u ?_,fun _ _ q => q.more u,?_⟩,z⟩
  · rintro _ ⟨i,_,rfl⟩ y
    exact contact_sound (w₀:=w₀) m e y
  intro i g p b j
  have v₀ := contact_hit (w₀:=w₀) m e g p h j
  exact u.has (e₀:=(addr R (R.ofAxis i),i.val,v.order a))
    ⟨_,b,by dsimp only;rw [Nat.add_sub_cancel];exact v₀⟩ (Nat.zero_lt_one.trans (m.writes.order _ h)).ne'

end NR53.Reserve
