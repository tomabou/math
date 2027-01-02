import NR15.Tier.CyStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


open Spin.Fold NR15.Tier.Track Finset
namespace Record
variable {a v : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
    {test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop}


open Cedar


open Branched.Reduce Branched.Reduce.Peel

open Lobby

open Spin.Deferred.Mixed NR53.Repair.Actual.Gauge
variable {μ : Fin n → Fin n}

variable {w : Set (Fin n) → Bool → Prop}

def quantity (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) : List (Slip F (Fin n)) → ℕ
  | [] => 0
  | a::xs => quantity χ w i xs + if i ∈ a.domain ∧ w a.domain (χ a.center) then a.width.toNat else 0

theorem broad_quantity : quantity χ w i (broad xs) ≤ quantity χ w i xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [broad,List.filter_cons]
    split
    · rw [quantity,quantity]; exact Nat.add_le_add_right ih _
    rw [quantity]
    exact ih.trans (Nat.le_add_right _ _)

theorem insert_quantity :
    quantity χ w i (Fold.insert a xs) ≤ quantity χ w i (a::xs) := by
  cases xs with
  | nil => exact le_rfl
  | cons v xs =>
    rw [Fold.insert]
    split
    · rename_i h
      simp only [quantity,Fold.joined,h.1,h.2]
      by_cases x : i ∈ v.domain <;> by_cases y : w v.domain (χ v.center) <;> simp [x,y] <;> omega
    exact le_rfl

theorem compress_quantity :
    quantity χ w i (Fold.fold xs) ≤ quantity χ w i xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [Fold.fold]
    exact insert_quantity.trans (by rw [quantity,quantity];exact Nat.add_le_add_right ih _)

theorem read_quantity (h : Read (orderTag n κ) 0 xs) :
    quantity χ w i xs =
      ∑ k ∈ range xs.length, if i ∈ Old.area n κ k ∧ w (Old.area n κ k) (χ (Old.pin n κ k)) then
        (κ.2.1.2 k).2.2.2.1.toNat else 0 := by
  induction xs with
  | nil => simp [quantity]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    have y : Old.area n κ xs.length = a.domain := Set.ext h.1.area
    have z : (κ.2.1.2 xs.length).2.2.2.1 = a.width := h.1.time
    rw [quantity,ih h.2,List.length_cons,sum_range_succ,y,z,pin h.1]

theorem traced (u : Trace n κ η) :
    amount n η χ w i ≤ amount n κ χ w i := by
  obtain ⟨xs,h,v⟩ := u
  have y := (broad_quantity (xs:=Fold.fold xs) (i:=i) (w:=w) (χ:=χ)).trans compress_quantity
  rw [read_quantity v.2,read_quantity h.2,← h.1,← v.1] at y
  exact y

theorem retained (e : Weave.Shadow χ κ χ (Retie.next n κ fees)) :
    amount n (Retie.next n κ fees) χ w i = amount n κ χ w i := by
  apply Finset.sum_congr rfl
  intro k h
  have y : k < κ.1 := mem_range.mp h
  have s := e.2 k y
  have z := s.grade
  unfold Weave.imprint at z
  rw [s.area] at z
  have m : χ (Old.pin n κ k) = χ (Old.pin n (Retie.next n κ fees) k) := by
    unfold Branched.signs at z
    split at z <;> split at z <;> first | omega | rename_i u v; simp [u,v]
  have t : ((Retie.next n κ fees).2.1.2 k).2.2.2.1 = (κ.2.1.2 k).2.2.2.1 :=
    congrArg (fun t => t.2.1) (Matching.retie_eq (n:=n) y fees)
  rw [s.area,m,t]
end Record
end Arc
end Pinnacle.Express
end NR53.Repair.Actual.Middle.Veil

