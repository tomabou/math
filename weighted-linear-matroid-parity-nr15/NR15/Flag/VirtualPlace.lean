import NR15.Flag.VirtualLeaf
import NR15.Root.MdBroad
import NR15.Flag.LobbyReserve
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

def place : ℕ → Upper (Fin n) → Upper (Fin n)
  | _, .real a => .real a
  | r, .cut l a => if r = 0 then .cut l a else .rise r (.cut (l-r) a)
  | r, .merge a b => .merge (place r a) (place r b)
  | r, .rise l a => .rise l (place (r-l.toNat) a)

def Room (q : Fin n → ℕ) : ℕ → Upper (Fin n) → Prop
  | _, .real _ => True
  | r, .cut l a => (r:ℤ) < l ∧ ∀ i ∈ a.zone, q i = r
  | r, .merge a b => Room q r a ∧ Room q r b
  | r, .rise l a => Room q (r-l.toNat) a

@[simp] theorem zone (r : ℕ) (c : Upper (Fin n)) : (place r c).zone = c.zone := by
  induction c generalizing r with
  | real => rfl
  | cut => rw [place];split <;> rfl
  | rise _ _ h => exact h _
  | merge _ _ h g => exact congrArg₂ (· ∪ ·) (h r) (g r)

@[simp] theorem hidden (r : ℕ) (c : Upper (Fin n)) : (place r c).hidden = c.hidden := by
  induction c generalizing r with
  | real => rfl
  | cut => rw [place];split <;> rfl
  | rise _ _ h => exact h _
  | merge _ _ h g => exact congrArg₂ (· ∪ ·) (h r) (g r)

theorem together (r : ℕ) (c : Upper (Fin n)) (i j : Fin n) :
    (place r c).full.together i j ↔ c.full.together i j := by
  induction c generalizing r with
  | real => rfl
  | cut => rw [place];split <;> exact Iff.rfl
  | rise l a =>
    change i ∈ (place _ a).zone ∧ j ∈ (place _ a).zone ↔ i ∈ a.zone ∧ j ∈ a.zone
    rw [zone]
  | merge _ _ h g => exact or_congr (h r) (g r)

theorem strong (e : Strong c) (r : ℕ) : Strong (place r c) := by
  induction c generalizing r with
  | real => exact e
  | cut =>
    rw [place];split
    · exact e
    exact ⟨e,e⟩
  | rise l a ih => exact ⟨ih e.1 _,by rw [zone];exact e.2⟩
  | merge _ _ h g => exact ⟨h e.1 _,g e.2 _⟩

theorem uniform (e : c.uniform s) (r : ℕ) : (place r c).uniform s := by
  induction c generalizing r with
  | real => exact e
  | cut => rw [place];split <;> exact e
  | rise _ _ h => exact h e _
  | merge _ _ h g => exact ⟨h e.1 _,g e.2 _⟩

theorem lasting (e : c.Lasting ρ s) (r : ℕ) : (place r c).Lasting ρ s := by
  induction c generalizing r with
  | real => trivial
  | cut => rw [place];split <;> exact e
  | rise _ _ h => exact h e _
  | merge _ _ h g => exact ⟨h e.1 _,g e.2 _⟩

theorem labels {f : Fin n → Fin n} (e : Refill.Labels f ρ c) (r : ℕ) :
    Refill.Labels f ρ (place r c) := by
  induction c generalizing r with
  | real => exact e
  | cut => rw [place];split <;> exact e
  | rise _ _ h => exact h e _
  | merge _ _ h g => exact ⟨h e.1 _,g e.2 _⟩

def gauge (r : ℕ) : Gauge := (r-1,min r 1)

theorem move (r : ℕ) (l : ℤ) : step (gauge r) l = gauge (r-l.toNat) := by
  unfold step gauge
  split <;> apply Prod.ext <;> simp only <;> omega

theorem win_iff {r : ℕ} {l : ℤ} : wins (gauge r) l ↔ 0 < r ∧ r ≤ l.toNat := by
  simp only [gauge,wins];omega

theorem spacious (r : ℕ) (c : Upper (Fin n)) : Spacious (gauge r) (place r c) := by
  induction c generalizing r with
  | real => trivial
  | cut =>
    rw [place];split
    · subst r; rfl
    exact wins.next (win_iff.mpr (by omega))
  | rise l a h => rw [place,Spacious,move]; exact h _
  | merge _ _ h g => exact ⟨h _,g _⟩

theorem far (t : ℕ) (c : Upper (Fin n)) : Spacious (t,1) (place (t+1) c) := by
  simpa [gauge] using spacious (t+1) c

theorem Room.site (h : Room q r c) (a : (place r c).Site l α) :
    ∃ t : ℕ, c.Site (l+t) α ∧ ∀ i ∈ α.zone, q i = t := by
  induction c generalizing r with
  | real => exact False.elim a
  | cut k β =>
    rw [place] at a
    split at a
    · next f =>
        subst r
        exact ⟨0,by simpa using a,by obtain ⟨_,rfl⟩ := a; exact h.2⟩
    obtain ⟨e,rfl⟩ := a
    exact ⟨r,⟨by omega,rfl⟩,h.2⟩
  | rise _ _ ih => exact ih h a
  | merge _ _ u v =>
    rcases a with a|a
    · obtain ⟨t,m,g⟩ := u h.1 a
      exact ⟨t,.inl m,g⟩
    obtain ⟨t,m,g⟩ := v h.2 a
    exact ⟨t,.inr m,g⟩

theorem Room.origin (h : Room q r c) (a : c.Site l α) :
    ∃ t : ℕ, (place r c).Site (l-t) α ∧ ∀ i ∈ α.zone, q i = t := by
  induction c generalizing r with
  | real => exact False.elim a
  | cut =>
    obtain ⟨rfl,rfl⟩ := a
    refine ⟨r,?_,h.2⟩
    rw [place]
    split
    · subst r; simp [Upper.Site]
    exact ⟨rfl,rfl⟩
  | rise _ _ ih => exact ih h a
  | merge _ _ u v =>
    rcases a with a|a
    · obtain ⟨t,m,g⟩ := u h.1 a
      exact ⟨t,.inl m,g⟩
    obtain ⟨t,m,g⟩ := v h.2 a
    exact ⟨t,.inr m,g⟩

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

