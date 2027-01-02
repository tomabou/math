import NR15.Tier.ObRoll
import NR15.Tier.OcFoot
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


theorem Bundle.consumed (h : Bundle n κ c u) (w : Lives e κ b t)
    (a : j+k ≤ c.1) (l : b ≤ cut c j) (g : cut c (j+k) ≤ b+t) :
    (record u j z k).1 ≤ z.1 + k*m := by
  induction k with
  | zero => simp [record,scan]
  | succ k ih =>
    have p : j+k < c.1 := a
    have h₀ : cut c (j+k) ≤ cut c (j+k+1) := (h.cuts.step _ p).le
    have h₁ := l.trans (h.cuts.mono (Nat.le_add_right _ k) p.le)
    have h₂ : cut c (j+k+1) ≤ b+t := g
    have r := ih p.le (h₀.trans h₂)
    change (Log.append (u.2.1 (j+k)) (u.2.2 (j+k)) (record u j z k) u.1.1).1 ≤ z.1 + (k+1)*m
    rw [append_size,h.width,Nat.succ_mul,← Nat.add_assoc]
    apply Nat.add_le_add r
    apply count_slots (e:=e)
    intro i d
    apply w.bound (l:=cut c (j+k+1) - cut c (j+k)) h₁ (by omega)
    obtain ⟨q,y,x,rfl⟩ := h.source
    rw [← x.read h.sane p]
    exact d

end NR15.Reel
