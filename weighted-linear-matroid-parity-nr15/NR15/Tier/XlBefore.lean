import NR15.Tier.WvProject
import NR15.Tier.XeTone
import NR15.Tier.XfCurve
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

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}


/-- A level can be evaluated at any cut through its flat part. -/
theorem flat_basis (q : RunsTo u color m) (e : k ≤ o) (g : o ≤ m)
    (a : u.tall k i = u.tall o i) : u.basis k z₁ i = u.basis o z₁ i := by
  induction o with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero e
    rfl
  | succ o ih =>
    rcases eq_or_lt_of_le e with rfl|b
    · rfl
    have t := Nat.le_of_lt_succ b
    have l : u.tall k i ≤ u.tall o i := tall_increasing u i t
    have v : u.tall o i ≤ u.tall (o+1) i := tall_increasing u i (Nat.le_succ o)
    have r := q o g
    have s := r.positive
    have p : i ≠ u.top o := by
      intro h
      rw [u.tall_next,ite_eq_left (show i ∈ u.zone o from h.symm ▸ r.held)] at a
      omega
    rw [basis_next r,ite_eq_right p,add_zero]
    exact ih t (Nat.le_of_succ_le g) (by omega)

theorem last_height (_s : o ≤ m) (x : Age u i k (u.tall o i - 1)) :
    k < o ∧ u.tall (k+1) i = u.tall o i := by
  have y : k < o := by
    by_contra! b
    have h : u.tall o i ≤ u.tall k i := tall_increasing u i b
    have := x.start
    omega
  have w : u.tall (k+1) i ≤ u.tall o i := tall_increasing u i y
  have := x.stop
  exact ⟨y,by omega⟩

theorem Age.final (q : RunsTo u color m) (d : o ≤ m)
    (x : Age u i k (u.tall o i - 1)) (b : j ∈ u.zone k) :
    Age u j k (u.tall o j - 1) := by
  have f : RunsTo u color o := fun _ e => q _ (e.trans_le d)
  have h := x.shifted f (last_height d x).1 b
  convert h using 1
  omega

theorem Age.within (r : u.tall o i = u'.tall l' i)
    (x : Age u i k (u.tall o i - 1))
    (g : ContainedBelow u m u' m' i (u.tall o i)) (b : o ≤ m) (c : l' ≤ m') :
    ∃ t < l', Age u' i t (u'.tall l' i - 1) ∧ WitnessAt u u' i k t := by
  have p := (last_height b x).1
  obtain ⟨t,z,f,q⟩ := g k (p.trans_le b) _ (by omega) x
  rw [r] at f
  exact ⟨_,(last_height c f).1,f,q⟩

end NR15.Radius
