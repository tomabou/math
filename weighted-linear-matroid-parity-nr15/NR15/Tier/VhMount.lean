import NR15.Tier.VgMount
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


theorem split_at (h : k < xs.length) :
    ∃ ys c ws, xs = ys ++ c :: ws ∧ k = ws.length := by
  induction xs with
  | nil => simp at h
  | cons c xs ih =>
    rw [List.length_cons] at h
    by_cases e : k = xs.length
    · exact ⟨[],c,xs,rfl,e⟩
    obtain ⟨ys,b,ws,t,u⟩ := ih (by omega)
    exact ⟨c::ys,b,ws,by rw [List.cons_append,t],u⟩

theorem mount_of_has (x : Has (orderTag n κ) k a₀) (y : Has (orderTag n κ') o a₀)
    (v : ∀ i ∈ Old.area n κ k, Glass.depth κ i.val k = Glass.depth κ' i.val o) :
    Mount n κ κ' k o := by
  have g : (κ.2.1.2 k).1 = (κ'.2.1.2 o).1 := x.pin.trans y.pin.symm
  have t : Old.pin n κ k = Old.pin n κ' o := by simp only [Old.pin,g]
  refine ⟨x.valid,y.valid,(Set.ext x.area).trans (Set.ext y.area).symm,t,
    congrArg Int.toNat (x.time.trans y.time.symm),?_,fun i p => ?_⟩
  · rw [Old.delta,Old.delta,t,x.row,y.row]
  rw [mountSlot,mountSlot,v _ p]

theorem Safe.trim (w : Safe n κ d₀) (u : Stack n κ xs) (s : Stack n κ' (trimmed xs))
    (h : k < κ.1) (v : Protected n κ d₀ k)
    (r : ∀ i ∈ Old.area n κ k, mountSlot κ i k ≤ d₀ i) :
    ∃ o, Mount n κ κ' k o := by
  obtain ⟨ys,c,ws,rfl,rfl⟩ := split_at (show k < xs.length by rwa [← u.1])
  obtain ⟨zs,e,_⟩ := w.layer u.2 v
  have a := peel_before u.2
  have z := (w.stays a v).1
  have t : trimmed (ys ++ c::ws) = broad zs ++ c :: trimmed ws := by
    simp [trimmed,e,broad,tiny,z]
  rw [t] at s
  have b := peel_before s.2
  rw [Read,Nat.zero_add] at a b
  refine ⟨_,mount_of_has a.1 b.1 (fun i g => ?_)⟩
  rw [tallied a.2,tallied b.2]
  have f := r i g
  rw [mountSlot,tallied a.2] at f
  exact (w.tally_eq a.2 ((Nat.le_succ _).trans f)).symm

theorem trace_le (h : Trace n κ κ') (i : Fin n) :
    Glass.depth κ' i.val κ'.1 ≤ Glass.depth κ i.val κ.1 := by
  obtain ⟨xs,x,s⟩ := h
  rw [x.1,s.1,tallied x.2,tallied s.2]
  exact tally_le xs i

end Prefixes
end NR53.Repair.Actual.Middle.Veil
