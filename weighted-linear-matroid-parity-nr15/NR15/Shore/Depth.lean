import NR15.Shore.Book
import NR15.Root.HiSheltered
import NR15.Crown.Course
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR15.Ridge
variable {L : List (Stroke F n)} {X Y : Deck F n}
local notation "A₀" => deck n x
local notation "A₁" => deck n y

namespace Registry
variable (c : Registry n x f) (h : Level.Sound n x)
include c h

theorem index (d : k < U) (r : i ∈ P k) :
    (f.2.1.2 k).1 = (tip (deck n x) (above f i U k) i).val := by
  rw [label_eq,Level.head_eq h (c.bound d r).le,c.position d r]

theorem area (d : k < U) (r : i ∈ P k) :
    P k = zone (deck n x) (above f i U k) i := by
  rw [zone_eq h]
  exact c.group h.own h.order d r (c.index h d r)

omit h in
theorem data (d : k < U) (r : i ∈ P k) :
    (item f k i.val).2 =
      (duration (x.2 i.val) (above f i U k),coeff (deck n x) (above f i U k) i) := by
  rw [c.value d r]
  have b : count f i k + 1 + above f i U k = (x.2 i.val).2.1 :=
    (up r d).trans (c.height i)
  unfold coeff
  generalize above f i U k = t at b ⊢
  have q : (x.2 i.val).2.1-(t+1) = count f i k := by omega
  change _ = (_,(Ridge.cell (x.2 i.val) t).2.2.1)
  rw [Ridge.cell,q]
  cases t with
  | zero =>
    rw [shaft,ite_eq_left (by omega),ite_eq_left (by omega),duration]
  | succ t =>
    have z : count f i k + 1 ≠ (x.2 i.val).2.1 := by omega
    rw [shaft,ite_eq_right z,ite_eq_right z,duration,Ridge.cell,show (x.2 i.val).2.1 - (t+1) =
      count f i k+1 by omega]

end Registry

theorem offsets (e : Trail X Y L) (u : Ridge.width X Y L i ≤ d) (h : d ≤ Ridge.high X i)
    (w : j ∈ zone X d i) :
    Ridge.width X Y L j = Ridge.width X Y L i ∧ Ridge.high X i + Ridge.high Y j = Ridge.high X j + Ridge.high Y i := by
  induction e generalizing d with
  | nil => simp [Ridge.width,Ridge.low, Nat.add_comm]
  | @cons b r L v e ih =>
    rw [Trail.step v i e] at u
    let t := d + r.rise i - r.fall i
    have h₁ : d + r.rise i = t + r.fall i := by unfold t;omega
    obtain ⟨ht,q,_⟩ := v.zone_eq h h₁
    obtain ⟨m,g⟩ := v.same h w
    obtain ⟨a,b⟩ := ih (d:=t) (by omega) ht (q ▸ w)
    rw [Trail.step v i e,Trail.step v j e,a,m,g]
    have y := v.height i
    have z := v.height j
    omega

end NR15.Root.High.Logbook
