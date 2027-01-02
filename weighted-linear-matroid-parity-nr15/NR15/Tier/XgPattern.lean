import NR15.Tier.XfCurve
import NR15.Tier.XfColor
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}


/-- The old layer and the provisional layer have the same support and
pivot colour at every quiet tick, even when one of them was subdivided. -/
def Pattern (u : Route F n Y) (m : ℕ) (v : Route F n Y') (l : ℕ) (i : Fin n)
    (color : Fin n → Bool) (top : ℤ) :=
  ∀ k < m, ∀ h < top, Age u i k h →
    ∃ t < l, Age v i t h ∧ u.zone k = v.zone t ∧ color (u.top k) = color (v.top t)

structure Synchronous (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool)
    (m l : ℕ) (π init : Fin n → ℤ) : Prop extends Report u v color m l π init where
  below : ∀ i, Quiet (u.owner m) π init i → Pattern u m v l i color (u.tall m i)

theorem Synchronous.next (a : Synchronous u u' color o m₀ π init)
    (d : Report u u'' color (o+b) m₁ π init)
    (q : Segment u color o b s)
    (r : ∀ j, Quiet (u.owner (o+b)) π init j →
      ContainedBelow u' m₀ u'' m₁ j (u'.tall m₀ j)) :
    Synchronous u u'' color (o+b) m₁ π init := by
  have l : o ≤ o+b := Nat.le_add_right _ _
  refine ⟨d,?_⟩
  intro i z k e h h₁ x
  rcases lt_or_ge k o with t|t
  · have y := z.down d.old l
    obtain ⟨j,f,p,g,w⟩ := a.below i y k t h (x.end_height t) x
    obtain ⟨v,f',p',u⟩ := r i z j f h (p.end_height f) p
    exact ⟨v,f',p',g.trans u.zone,w.trans (congrArg _ u.top)⟩
  obtain ⟨t',f,y,v⟩ := d.at_age z e x
  refine ⟨t',f,y,v,latest_colour a.toReport d q ?_ z t e x f y⟩
  intro j w
  apply (r j w).employed le_rfl
  rw [← a.size j (w.down d.old l),← d.size j w]
  exact tall_increasing u j l

theorem Pattern.transport (a : Pattern u m u' m₀ i color h)
    (b : ContainedBelow u' m₀ u'' m₁ i l) (e : l ≤ h) :
    Pattern u m u'' m₁ i color l := by
  intro k g t w x
  obtain ⟨j,f,p,g₁,w₁⟩ := a k g t (w.trans_le e) x
  obtain ⟨v,f',p',u⟩ := b j f t w p
  exact ⟨v,f',p',g₁.trans u.zone,w₁.trans (congrArg _ u.top)⟩

end NR15.Radius
