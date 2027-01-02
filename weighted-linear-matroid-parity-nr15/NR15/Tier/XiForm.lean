import NR15.Tier.XiShade
import NR15.Tier.XhClean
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

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}

variable {root' : Fin n → Fin n} {z' : Cabinet F} {y' : Refill.File F}
  {c' : Fin n → Bool} {u₁ : Route F n Y'}
local notation "S" => route root' y' F₀

variable {init : Fin n → ℤ}

structure Matches (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool)
    (m : ℕ) : Prop where
  zone : ∀ k < m, u.zone k = v.zone k
  width : ∀ k < m, u.dur k = v.dur k
  bit : ∀ k < m, color (u.top k) = color (v.top k)

theorem Matches.height (f : Matches u u' color m) (e : k ≤ m) :
    u.tall k i = u'.tall k i := by
  apply sum_congr rfl
  intro j h
  have y := (mem_range.mp h).trans_le e
  rw [f.zone _ y,f.width _ y]

theorem Matches.present (f : Matches u u' color m) (e : k < m)
    (x : Age u i k h) : Age u' i k h :=
  ⟨by rw [← f.zone _ e];exact x.live,by rw [← f.height e.le];exact x.start,
    by rw [← f.height e];exact x.stop⟩

theorem Matches.shortened (f : Matches (R) (S) color y.count) (e : y.count = y'.count)
    (s : Coat.Short color y.tape) : Coat.Short color y'.tape := by
  intro k b o g u v
  change k < y'.count at b
  change o < y'.count at g
  rw [← e] at b g
  exact s k b o g ((f.zone _ b).trans (u.trans (f.zone _ g).symm))
    ((f.bit _ b).trans (v.trans (f.bit _ g).symm))

theorem retied (a : Old.Source τ y r β π p init J C W)
    (cost : ∀ i, π i = fees i.val)
    (out : y'.tape = Retie.next n y.tape fees) (leaf : ∀ i, π i = y'.table.2 i.val)
    (q : RunsTo (R) (rowBits n y.rows) y.count)
    (s : RunsTo (S) (rowBits n y.rows) y'.count) :
    Matches (R) (S) (rowBits n y.rows) y.count := by
  let x := Retie.job n y.tape fees
  have e : y.count = y'.count := by unfold Refill.File.count;rw [out];rfl
  rw [← e] at s
  have z (k) (d : k < y.count) : (R).zone k = (S).zone k := by
    change Old.area n y.tape k = Old.area n y'.tape k
    rw [out]
    exact (Forest.fresh_zone x k d).symm
  have t (k) (d : k < y.count) : (R).dur k = (S).dur k := by
    change (y.flags k).2.2.2.1.toNat = (y'.tape.2.1.2 k).2.2.2.1.toNat
    rw [out]
    change _ = (x.newFlags k).2.2.2.1.toNat
    have u : k < x.count := d
    rw [Postorder.Job.newFlags,tab_in _ _ u,Postorder.Job.actions,tab_in _ _ u]
    rfl
  have b : (R).price 0 = (S).price 0 :=
    funext fun i => (a.cost i).symm.trans (leaf i)
  exact ⟨z,t,(shade q s z t b (fun _ d => Vote.between_each a cost out leaf d)).1⟩

end NR15.Radius
