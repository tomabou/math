import NR15.Exception.Crew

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


namespace Config
variable (p : Profile n d N H b Q κ m w Z g)
include p

theorem proper (h : k < κ.1) : Proper n d κ k := by
  refine ⟨p.tape.addr _ h,p.tape.pivot _ h,p.tape.diag _ h,p.tape.inside _ h,?_⟩
  intro i r
  simpa [rowBits] using p.tape.color k h i r

theorem address (h : k < κ.1) : src k = (tip k).val := (proper p h).point_eq

theorem label (h : k < κ.1) : val₀ k = (g (tip k)).val := by
  rw [group,address p h,p.map]

theorem value (h : k < κ.1) (i : Fin n) : entry κ k i.val = - Old.delta n κ k i := by
  rw [entry,(proper p h).raw_eq h]

theorem side (u : Mode n d a l) : a ≤ n ∧ l ≤ n ∧ (a = n ∨ a = d) := by
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p.rows,le_rfl,Or.inr rfl⟩
  exact ⟨le_rfl,p.rows,Or.inl rfl⟩

theorem support (u : Mode n d a l) (x₁ : x < a) (y₁ : k < κ.1) (e : entry κ k x ≠ 0) :
    val₀ k = w x ∧ src k < a := by
  let i : Fin n := ⟨x,x₁.trans_le (side p u).1⟩
  have h : Old.delta n κ k i ≠ 0 := by
    change entry κ k i.val ≠ 0 at e
    rwa [value p y₁,neg_ne_zero] at e
  change val₀ k = w i.val ∧ _
  rw [p.map,label p y₁,p.equal k y₁ i h,address p y₁]
  exact ⟨rfl,(proper p y₁).retained (e:=false) y₁ (side p u).2.2 (i:=i) x₁ e⟩

end Config


end NR15.Exception.Crew
