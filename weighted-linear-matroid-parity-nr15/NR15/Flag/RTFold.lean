import NR15.Flag.RTQuoted

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR15.Radius NR15.Height NR15.Tier.Track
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


open Wedge.Spin.Fold
variable {a₀ b₀ : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
  {S A : Finset (Fin n)} {g t h : ℤ}
open NR15.Coat

theorem priced (q : RunsTo u color m) (w : Quoted u m κ)
    (v : xs.length < m) (r : Fold.Has (orderTag n κ) xs.length a₀) :
    u.zone xs.length = a₀.domain ∧ u.top xs.length = a₀.center ∧
      (u.dur xs.length:ℤ) = a₀.width ∧
      u.price xs.length a₀.center = a₀.bottom ∧
      u.price (xs.length+1) a₀.center = a₀.bottom + a₀.width := by
  have y : u.top xs.length = a₀.center := by
    rw [← w.pin _ v]
    have f : (κ.2.1.2 xs.length).1 = a₀.center.val := r.pin
    simp [Old.pin,f]
  have b : (u.dur xs.length:ℤ) = a₀.width := (w.length _ v).symm.trans r.time
  have z : u.price xs.length a₀.center = a₀.bottom := by
    rw [← y,← w.price _ v]
    exact r.base
  have a := q _ v
  refine ⟨(w.area _ v).trans (Set.ext r.area),y,b,z,?_⟩
  rw [← y,a.costs,ite_eq_left a.held,Wedge.stretch,ite_eq_left rfl,y,b,z]

theorem first_price (q : RunsTo u color m) (w : Quoted u m κ)
    (v : xs.length ≤ m) (r : Read (orderTag n κ) 0 xs)
    (z : Fold.fold xs = b₀::ys) :
    u.price xs.length b₀.center = b₀.bottom + b₀.width := by
  induction xs generalizing b₀ ys with
  | nil => simp [Fold.fold] at z
  | cons a xs ih =>
    rw [Read,zero_add] at r
    rw [List.length_cons] at v ⊢
    obtain ⟨_,_,_,y,d⟩ := priced (xs:=xs) q w v r.1
    rw [Fold.fold] at z
    cases h : Fold.fold xs with
    | nil =>
      rw [h,Fold.insert] at z
      cases z
      exact d
    | cons b ys =>
      rw [h,Fold.insert] at z
      split at z
      · rename_i t
        cases z
        have e := ih (Nat.le_of_succ_le v) r.2 h
        simp only [Fold.joined,← t.1]
        rw [← t.1,y] at e
        rw [d]
        omega
      cases z
      exact d

theorem folds (q : RunsTo u color m) (w : Quoted u m κ)
    (v : xs.length ≤ m) (r : Read (orderTag n κ) 0 xs) :
    charges i S A g t h (Fold.fold xs) ≤ charges i S A g t h xs := by
  induction xs generalizing h with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [Read,zero_add] at r
    rw [List.length_cons] at v
    have z := Nat.le_of_succ_le v
    refine le_trans (b:=charges i S A g t h (a::Fold.fold xs)) ?_
      (by rw [charges,charges];exact Nat.add_le_add_left (ih z r.2) _)
    rw [Fold.fold]
    cases y : Fold.fold xs with
    | nil => exact le_rfl
    | cons b ys =>
      rw [Fold.insert]
      split
      · rename_i k
        have e := first_price q w z r.2 y
        obtain ⟨_,_,a₁,a₂,_⟩ := priced (xs:=xs) q w v r.1
        exact fused k (by rw [← a₂,k.1,e]) (by rw [← a₁];omega)
      exact le_rfl


end NR15.Flag.RT
