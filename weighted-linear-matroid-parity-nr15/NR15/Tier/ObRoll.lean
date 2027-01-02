import NR15.Tier.OaSegment
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}


def record (u : Moves F) (j : ℕ) (z : Log.Book F) : ℕ → Log.Book F :=
  scan z fun k a => Log.append (u.2.1 (j+k)) (u.2.2 (j+k)) a u.1.1

structure Bundle (n : ℕ) [NeZero n] (κ : Replace.Packet F) (c : Postorder.Split.Table)
    (u : Moves F) : Prop where
  sane : Sane n κ
  source : ∃ p x, Ranges n κ c p x ∧ u = pushers n c p x

namespace Bundle
variable (h : Bundle n κ c u)

include h

theorem cuts : Runs.Blocks κ.1 (fun o => (κ.2.1.2 o).1) c := by
  obtain ⟨_,_,r,_⟩ := h.source
  exact r.blocks

theorem width : u.1.1 = n := by
  obtain ⟨_,_,_,rfl⟩ := h.source
  rfl

theorem length : u.1.2 = c.1 := by
  obtain ⟨_,_,_,rfl⟩ := h.source
  rfl

theorem track (a : j+k ≤ c.1) (v : Valid n z) :
    Valid n (record u j z k) ∧
    product n (record u j z k) =
      product n z * full n κ (cut c j) (cut c (j+k) - cut c j) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.sub_self,show full n κ (cut c j) 0 = 1 from rfl,Matrix.mul_one]
    exact ⟨v,rfl⟩
  | succ k ih =>
    have e : j+k < c.1 := a
    have r₀ : cut c j ≤ cut c (j+k) := h.cuts.mono (Nat.le_add_right j k) e.le
    have r₁ := (h.cuts.step _ e).le
    obtain ⟨w,t⟩ := ih e.le
    obtain ⟨p,x,r,rfl⟩ := h.source
    obtain ⟨i,y,f,l⟩ := full_cut r h.sane e
    let U := pushers n c p x
    change Valid n (Log.append (U.2.1 (j+k)) (U.2.2 (j+k)) (record U j z k) n) ∧
      product n (Log.append (U.2.1 (j+k)) (U.2.2 (j+k)) (record U j z k) n) = _
    rw [show U.2.1 (j+k) = i.val from y]
    have m := Log.append_product (g:=U.2.2 (j+k)) (s:=i) w f le_rfl
    refine ⟨m.1,?_⟩
    rw [m.2,t,l,Matrix.mul_assoc]
    have d : cut c (j+(k+1)) - cut c j =
        (cut c (j+k) - cut c j) + (cut c (j+k+1) - cut c (j+k)) := by
      rw [← Nat.add_assoc];omega
    rw [d,full_cat,Nat.add_sub_of_le r₀]

end Bundle
end NR15.Reel
