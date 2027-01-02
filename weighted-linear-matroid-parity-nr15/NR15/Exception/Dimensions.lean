import NR15.Exception.Indices
import NR15.Exception.Support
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


theorem count_times (i : Fin n) (p : Profile n d N H b Q κ m w Z g) (a : ℕ) :
    count (timesId a κ w i.val) ≤ 6*b := by
  rw [(times_ok ..).size]
  apply le_trans _ (p.slots i)
  apply card_le_card
  intro k e
  obtain ⟨g₀,h⟩ := mem_filter.mp e
  have t := mem_range.mp g₀
  have r := ((time_hit t).mp h).1
  rw [Config.label p t] at r
  exact mem_filter.mpr ⟨g₀,Fin.ext r⟩

theorem marked (h : Profile n d N H b Q κ m w Z g) (i : Fin n) :
    count (marksId n w m i.val) = quantity Z g i := by
  have y : Runs (marksId n w m i.val) n := built _ _
  rw [y.size,Size,quantity]
  symm
  apply card_bij (fun j _ => j.val)
  · intro j e
    obtain ⟨a,b₀⟩ := mem_filter.mp e
    refine mem_filter.mpr ⟨mem_range.mpr j.isLt,?_⟩
    change tab false n (fun x => decide (w x = i.val) && m x) j.val = true
    rw [tab_in _ _ j.isLt,h.map,b₀,(h.marks j).mpr a]
    simp
  · intro j _ l _ v₀
    exact Fin.ext v₀
  intro j e
  obtain ⟨u,q⟩ := mem_filter.mp e
  have r := mem_range.mp u
  let x : Fin n := ⟨j,r⟩
  change tab false n (fun x => decide (w x = i.val) && m x) x.val = true at q
  rw [tab_in _ _ x.isLt,Bool.and_eq_true_iff,h.map,decide_eq_true_eq] at q
  exact ⟨x,mem_filter.mpr ⟨(h.marks x).mp q.2,Fin.ext q.1⟩,rfl⟩

theorem local_axes (h : Profile n d N H b Q κ m w Z g) (d₀ : a ≤ n) (i : Fin n) :
    count (axisId a w i.val) = (owners g a i).card := by
  rw [(axes_ok ..).size,Size,owners]
  symm
  apply card_bij (fun j _ => j.val)
  · intro j e
    obtain ⟨_,p₀,c₀⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨mem_range.mpr c₀,(axis_hit c₀).mpr (by rw [h.map,p₀])⟩
  · exact fun x _ y _ v₀ => Fin.ext v₀
  intro j e
  obtain ⟨u,q⟩ := mem_filter.mp e
  have r := mem_range.mp u
  let x : Fin n := ⟨j,r.trans_le d₀⟩
  have t : w x.val = i.val := (axis_hit r).mp q
  rw [h.map] at t
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,Fin.ext t,r⟩,rfl⟩


end NR15.Exception.Crew
