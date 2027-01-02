import NR15.Flag.Matching
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


namespace Matching

structure Rows (n : ℕ) [NeZero n] (κ η : Replace.Packet F) where
  f : ℕ → ℕ
  g : ℕ → ℕ
  enter : ∀ k < κ.1, Mount n κ η k (f k)
  exit : ∀ l < η.1, Mount n κ η (g l) l
  left : ∀ k < κ.1, g (f k) = k
  right : ∀ l < η.1, f (g l) = l

theorem earlier (u : Mount n κ η k o) (v : Mount n κ η l r)
    (x : i ∈ Old.area n κ k) (y : i ∈ Old.area n κ l) : k < l ↔ o < r := by
  have g : i ∈ Old.area n η o := u.zone ▸ x
  have h : i ∈ Old.area n η r := v.zone ▸ y
  have a := u.rank i x
  have b := v.rank i y
  constructor
  · intro c
    have q := Charted.strict c x
    rw [a,b] at q
    rcases lt_trichotomy o r with s|s|s
    · exact s
    · subst r;exact (lt_irrefl _ q).elim
    exact (q.not_ge (Charted.strict s h).le).elim
  intro c
  have q := Charted.strict c g
  rw [← a,← b] at q
  rcases lt_trichotomy k l with s|s|s
  · exact s
  · subst l;exact (lt_irrefl _ q).elim
  exact (q.not_ge (Charted.strict s y).le).elim

theorem rows (a : Charted n κ χ z) (b : Charted n η χ₁ z)
    (d : Cedar.Distinct n κ) (g : Wide n κ) (w : Trace n η κ')
    (v : ∀ o < κ'.1, Old.pin n κ' o ∈ Old.area n κ' o) :
    Nonempty (Rows n κ κ') := by
  obtain ⟨u,s⟩ := maps a b d g w v
  choose! f p using u
  choose! g q using s
  refine ⟨f,g,p,q,?_,?_⟩
  · intro k h
    have r := p _ h
    have t := q _ r.new
    have c := a.tape.pivot _ h
    have y : Old.pin n κ k ∈ Old.area n κ (g (f k)) := by rw [t.zone,← r.zone];exact c
    exact le_antisymm (le_of_not_gt (fun e => lt_irrefl _ ((earlier r t c y).mp e)))
      (le_of_not_gt (fun e => lt_irrefl _ ((earlier t r y c).mp e)))
  intro l h
  have r := q _ h
  have t := p _ r.old
  have c := a.tape.pivot _ r.old
  exact le_antisymm (le_of_not_gt (fun e => lt_irrefl _ ((earlier r t c c).mpr e)))
    (le_of_not_gt (fun e => lt_irrefl _ ((earlier t r c c).mpr e)))

namespace Rows
variable (u : Rows n κ η)
include u

theorem forward (h : k < κ.1) : u.f k < η.1 := (u.enter _ h).new
theorem back (h : k < η.1) : u.g k < κ.1 := (u.exit _ h).old

theorem sums {A : Type*} [AddCommMonoid A] {v w : ℕ → A}
    (a : ∀ k < κ.1, v k = w (u.f k)) :
    ∑ k ∈ range κ.1, v k = ∑ k ∈ range η.1, w k :=
  sum_bij' (fun k _ => u.f k) (fun k _ => u.g k)
    (fun _ h => mem_range.mpr (u.forward (mem_range.mp h)))
    (fun _ h => mem_range.mpr (u.back (mem_range.mp h)))
    (fun _ h => u.left _ (mem_range.mp h)) (fun _ h => u.right _ (mem_range.mp h))
    (fun _ h => a _ (mem_range.mp h))

theorem count : κ.1 = η.1 := by
  simpa using u.sums (v:=fun _ => (1:ℕ)) (w:=fun _ => 1) (fun _ _ => rfl)

end Rows
end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
