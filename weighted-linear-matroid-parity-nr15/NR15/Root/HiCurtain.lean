import NR15.Root.HiWinds
import NR15.Root.HiImage
import NR15.Root.HiAgain
import NR53.UncutResetValid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)}

theorem shut_eq (u : Marks τ c) (C : Matrix (Fin n) (Fin n) F) :
    cut c C = Uncut.change C (Wedge.mask F (active τ)) := by
  ext i j
  simp only [cut,Uncut.change,Matrix.of_apply ,u i,u j,mask_axis]
  by_cases a₀ : dummyRow τ i
  · rw [ite_eq_right (show i ∉ active τ from fun q => q a₀)]
    simp [a₀]
  rw [ite_eq_left (show i ∈ active τ from a₀)]
  by_cases a₁ : dummyRow τ j
  · rw [ite_eq_right (show j ∉ active τ from fun q => q a₁)]
    simp [a₀,a₁]
  rw [ite_eq_left (show j ∈ active τ from a₁),axis_dot]
  simp [a₀,a₁]
  exact (dot_axis (C i) j).symm

theorem commute_mask (u : Spin.Confined A₀ α.zone) (e : α.zone = realm τ) :
    (Wedge.mask F (active τ)).comp (Spin.mat A₀) =
      (Spin.mat A₀).comp (Wedge.mask F (active τ)) := by
  apply axes
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases g : dummyRow τ i
  · have v : i ∉ α.zone := fun m => real_active τ (e ▸ m) g
    rw [u.axis v,mask_miss g,map_zero]
  rw [mask_mat u e (show i ∈ active τ from g),mask_hit (show i ∈ active τ from g)]

theorem commute_cut (u : Spin.Confined A₀ α.zone) (e : α.zone = realm τ) (b : Marks τ c) :
    Uncut.change (cut c C) (Spin.mat A₀) = cut c (Uncut.change C (Spin.mat A₀)) := by
  rw [shut_eq b,shut_eq b,compose_change,compose_change,commute_mask u e]

theorem unveil (u₀ : Supports A w L J S l τ pack α q P₀ A₀ H)
    (m₀ : readable n pack.1.table =
      cut pack.2.2 (Uncut.change C (Old.basis n pack.1.tape pack.1.count))) :
    cut pack.2.2 C = Spin.physical (wholeForm pack.1 H A₀) := by
  obtain ⟨_,_,a⟩ := u₀.full
  have w := a.whole
  apply change_injective (M:=Spin.mat A₀) _ w.inject
  have z : topForm H A₀ =
      Uncut.change (Spin.physical (wholeForm pack.1 H A₀)) (Spin.mat A₀) := Matrix.ext w.all
  have p : Old.basis n pack.1.tape pack.1.count = Spin.mat A₀ :=
    Old.final_basis u₀.order.kept.taped u₀.count
  rw [p,same_board u₀.board] at m₀
  rw [commute_cut u₀.built.confined u₀.area u₀.marks,← m₀,z]

theorem display (u₀ : Supports A w L J S l τ pack α q P₀ A₀ H)
    (m₀ : readable n pack.1.table =
      cut pack.2.2 (Uncut.change C (Old.basis n pack.1.tape pack.1.count)))
    (e : Uncut.Depicts pack.1.rows (cut pack.2.2 C) (fun i => pack.2.2 i.val) K₀) :
    Window.Displays n (convert pack).1 K₀ := by
  obtain ⟨_,_,a⟩ := u₀.full
  rw [unveil u₀ m₀] at e
  exact ⟨_,_,_,_,a.view_uncut u₀.marks u₀.uniform pack.2.1,e⟩

end Logbook
end NR15.Root.High
