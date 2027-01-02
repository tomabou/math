import NR15.Tier.XfFrame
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


/-- In the quiet part of a block, total pivot time of the opposite
colour is unchanged. -/
theorem unchanged (a : Report u u' color o m₀ π init)
    (d : Report u u'' color (o+b) m₁ π init)
    (q : Segment u color o b s)
    (r : ∀ j, Quiet (u.owner (o+b)) π init j → Occupied u' m₀ u'' m₁ j)
    (z : Quiet (u.owner (o+b)) π init i) (g : color i ≠ color s) :
    minutes u' m₀ i = minutes u'' m₁ i := by
  let T := univ.filter fun j => Quiet (u.owner (o+b)) π init j ∧ color j ≠ color s
  have e (j) : j ∈ T ↔ Quiet (u.owner (o+b)) π init j ∧ color j ≠ color s :=
    by simp [T]
  have p : o ≤ o+b := Nat.le_add_right _ _
  have f (j) (h : j ∈ T) := ((e j).mp h).1
  have w (j l) (h : u.owner (o+b) j = u.owner (o+b) l) (k : color j = color l) :
      j ∈ T ↔ l ∈ T := by
    rw [e,e,k]
    exact and_congr ⟨fun y => y.trans h.symm,fun y => y.trans h⟩ Iff.rfl
  apply frozen_minutes (T₀:=T) (fun j h => r _ (f j h)) _ ((e _).mpr ⟨z,g⟩)
  rw [← d.balance w f,← a.balance (T₀:=T)
    (fun j l h => w j l (join_after d.old p le_rfl h)) (fun j h => (f j h).down d.old p)]
  exact sum_congr rfl (fun j h =>
    minutes_still q (fun v => ((e j).mp h).2 (congrArg color v.symm)))

theorem latest_colour (a : Report u u' color o m₀ π init)
    (d : Report u u'' color (o+b) m₁ π init)
    (q : Segment u color o b s)
    (r : ∀ j, Quiet (u.owner (o+b)) π init j → Occupied u' m₀ u'' m₁ j)
    (z : Quiet (u.owner (o+b)) π init i) (l : o ≤ k) (e : k < o+b)
    (x : Age u i k h) (f : t < m₁) (y : Age u'' i t h) :
    color (u.top k) = color (u''.top t) := by
  have g : u.top k = s := by
    rw [← Nat.add_sub_cancel' l]
    exact q.same _ (by omega)
  rw [g]
  by_contra y₁
  let j := u''.top t
  have v : j ∈ u''.zone t := (d.new t f).held
  have w : j ∈ u.zone k := (d.zone z e x f y).symm ▸ v
  have m := z.across d.old e x.live w
  have z' := m.down d.old (Nat.le_add_right o b)
  have p := y.shifted d.new f v
  have y₂ := x.shifted d.old e w
  have y₃ : u'.tall m₀ j ≤ h + u''.tall m₁ j - u''.tall m₁ i := by
    rw [← d.size _ m,← d.size _ z,← a.size _ z']
    exact (tall_increasing u j l).trans y₂.start
  exact (r _ m).fresh (unchanged a d q r m (Ne.symm y₁)) f p y₃ rfl

end NR15.Radius
