import NR15.Exception.Stream
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w


open Matrix NR15.Handoff NR15.Transmit
local notation "L" => drive false (series (Reel.step n κ) (Prod.fst κ))

def sweep (n d b : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (w : Mem ℕ) (X : Grid F) :=
  mirror d n (execute n b n d κ m w (mirror n d (execute n b d n κ m w X)))

variable (p : Profile n d N H b Q κ m w Z g)
include p

theorem left (u₀ : Mode n d a l) (e : NR15.Handoff.Table a l K X) :
    NR15.Handoff.Table a l ((L) * K) (execute n b a l κ m w X) := by
  have v : NR15.Handoff.Table a l ((L) * K) (global κ X κ.1) := by
    refine driven (e:=false) (V:=global κ X) e ?_
    intro k q M u i j h w₀
    change _ = (drive false (Reel.step n κ k) * M) i j
    have f := Config.proper p q
    rw [after,u i j h w₀,f.action q]
    change _ = _ + entry κ k i.val * _
    by_cases r : entry κ k i.val = 0
    · rw [r,zero_mul,zero_mul]
    have z := f.retained (e:=false) q (Config.side p u₀).2.2 (i:=i) h r
    rw [f.point_eq,u _ _ z w₀]
  intro i j r u
  exact (executed p u₀ u r _).trans (v i j r u)

theorem moved (e : NR15.Root.Match.Lined (rowBits n d) K X) :
    NR15.Root.Match.Lined (rowBits n d) (transport (L) K) (sweep n d b κ m w X) := by
  have t : NR15.Handoff.Table d n K X := fun i j v _ => e i j (decide_eq_true v)
  have a₁ := left p (Or.inl ⟨rfl,rfl⟩) t
  have y := NR15.Transmit.turn_table (left p (Or.inr ⟨rfl,rfl⟩) (NR15.Transmit.turn_table a₁))
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at y
  exact fun i j q => y i j (of_decide_eq_true q) j.isLt


end NR15.Exception.Crew
