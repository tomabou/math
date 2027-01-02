import NR15.Tier.ByStorm
import NR15.Flag.RRMove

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

abbrev job (κ : Replace.Packet F) (fees : Mem ℤ) : Session F (Fin n) :=
  (Retie.job n κ fees).session (Equiv.refl _)

def Heard (κ : Replace.Packet F) (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F)
    (rel : Fin n → Fin n → Prop) (Δ : Set (Fin n)) (k : ℕ) : Prop :=
  ∃ L π' p B, Staged κ π J k L π' p B ∧ Audible rel Δ L π' p B

def Restricted (gate : Set (Fin n) → Prop) (rel : Fin n → Fin n → Prop)
    (Δ : Set (Fin n)) (chk : Check F (Fin n)) : Check F (Fin n) :=
  fun t L π p s l j v B => chk t L π p s l j v B ∧
    (gate L → Audible rel Δ L π (stretch p j l) B)

structure Scope (κ : Replace.Packet F) (fees : Mem ℤ) (π : Fin n → ℤ)
    (K : Form F (Fin n → F)) (χ : Fin n → Bool) (gate : Set (Fin n) → Prop) : Prop where
  st : Match.Straight n χ (Retie.next n κ fees)
  feed : (orderTag n κ).Feed ∅ π K (job κ fees)
  down : ∀ L U, L ⊆ U → gate U → gate L

namespace Scope
variable (u : Scope κ fees π K χ gate)
include u

set_option maxHeartbeats 2100000 in
theorem local_slot (w : Kept (Listening rel Δ (orderTag n κ).Known) r o α τ p s P A₀)
    (v : Start κ (job κ fees) π o α.zone τ)
    (fit : FitsInside α A₀ (physical K))
    (odd : ∀ i, s i % 2 = 1) (uni : α.uniform s)
    (together : ∀ i ∈ α.zone, ∀ j ∈ α.zone, α.together i j)
    (z : α.zone = Old.area n κ k) (m : o+α.nodes = k+1)
    (x : k < κ.1) (y : o ≤ k) :
    Heard (Retie.next n κ fees) π (physical K) rel Δ k := by
  obtain ⟨A,J,a,b,c,d⟩ := v.old
  obtain ⟨B,e⟩ := v.next
  obtain ⟨g,_⟩ := w.old_heard u.feed v.base fit a b c d
  obtain ⟨q,Q,E,h,ed⟩ := interval g odd uni v.prices e fit
  let η := Retie.next n κ fees
  have t : Kept (Listening rel Δ (orderTag n η).Known) true o α τ q s Q E := by
    let d := Retie.job n κ fees
    have e₀ : Kept (Listening rel Δ (d.next (Equiv.refl _)).Known) true o α τ q s Q E :=
      refine_check h (fun _ _ _ _ _ _ _ _ _ j => ⟨Postorder.Job.written j.1,j.2⟩)
    exact e₀
  have fr : (orderTag n η).Fresh o α.zone := by
    intro l a i b t
    apply v.fresh l a i b
    change i ∈ Old.area n κ l
    rw [← area (a.trans_le y |>.trans x) fees]
    exact t
  have eq : α.zone = Old.area n η k := z.trans (area x fees).symm
  refine ⟨_,_,_,_,staged u.st (Upper.Kept.real (ρ:=id) (quiet t)) fr v.base ed together eq m x,?_⟩
  change Audible rel Δ α.zone τ q E
  rw [eq]
  exact last_audible t y m.symm

set_option maxHeartbeats 1200000 in
theorem all (w : Kept (Restricted gate rel Δ (orderTag n κ).Known) r o α τ p s P A₀)
    (g : gate α.zone) : Kept (Listening rel Δ (orderTag n κ).Known) r o α τ p s P A₀ := by
  induction w with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge a b e h j =>
    exact .merge (h (u.down _ _ Set.subset_union_left g)) (j (u.down _ _ Set.subset_union_right g)) e
  | raise _ pos held allow legal off cross small bound m t h =>
    exact .raise (h g) pos held allow legal off cross small bound m ⟨t.1,t.2 g⟩
  | adjust _ o e h => exact .adjust (h g) o e

end Scope
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

