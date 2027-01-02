import NR15.Flag.MatchingFee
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

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

open NR15.Cedar NR15.Laurel NR53.Branched.Refill
variable {fees : Mem ℤ} {δ : Bool}


theorem retie_eq (u : k < κ.1) (fees : Mem ℤ) :
    ((Retie.next n κ fees).2.1.2 k).2.2 = (κ.2.1.2 k).2.2 := by
  let D := Retie.job n κ fees
  have a : D.spent k = 0 := by
    unfold Postorder.Job.spent
    generalize D.width = w
    induction w with
    | zero => rfl
    | succ w ih =>
      rw [scan,ih,ite_eq_right (show D.active k w ≠ true by exact Bool.false_ne_true),add_zero]
  have b : k < D.count := u
  change (D.newFlags k).2.2 = (D.flags k).2.2
  rw [Postorder.Job.newFlags,tab_in _ _ b,Postorder.Job.actions,tab_in _ _ b,a,sub_zero]

theorem retie_ticket (u : Tidy.Invoice n κ ν W) (fees : Mem ℤ) :
    Tidy.Invoice n (Retie.next n κ fees) ν W := by
  let y := Retie.next n κ fees
  have h (k : ℕ) (a : k < κ.1) (i : Fin n) :
      (orderTag n y).zone k i ↔ (A₁).zone k i := by
    change (y.2.1.2 k).2.2.2.2 i.val = true ↔ _
    rw [show (y.2.1.2 k).2.2 = _ from retie_eq (n:=n) a fees]
    rfl
  obtain ⟨Z,e,b⟩ := u.amount
  refine ⟨Z,e,fun cut v => ?_⟩
  have w : Touches (A₁) cut {i | i ∈ Z} := by
    intro k s d
    obtain ⟨j,x,p⟩ := v k s d
    exact ⟨j,x,(h k s j).mp p⟩
  refine le_trans ?_ (b cut w)
  change ∑ k ∈ range κ.1, Height.tally (orderTag n y) cut k ≤ _
  apply sum_le_sum
  intro k m
  have j := mem_range.mp m
  have q : linked (orderTag n y) cut k → linked (A₁) cut k := by
    rintro (e|⟨l,⟨i,r,t,u,g,d⟩,o⟩)
    · exact Or.inl e
    refine Or.inr ⟨l,⟨i,(h _ j i).mp r,t,u,(h _ u i).mp g,?_⟩,?_⟩
    · exact fun a s z b => d _ s z ((h _ (z.trans u) i).mpr b)
    change lower (cut k) (y.2.1.2 k).2.2.2.1 = _ at o
    rw [show (y.2.1.2 k).2.2 = _ from retie_eq (n:=n) j fees] at o
    exact o
  have e : beginAt (orderTag n y) k = beginAt (A₁) k :=
    congrArg Prod.fst (retie_eq (n:=n) j fees)
  have d : lengthAt (orderTag n y) k = lengthAt (A₁) k :=
    congrArg (fun t => t.2.1) (retie_eq (n:=n) j fees)
  rw [Height.tally,Height.tally,e,d]
  by_cases r : linked (orderTag n y) cut k
  · rw [ite_eq_left r,ite_eq_left (q r)]
  rw [ite_eq_right r]
  split <;> omega

end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
