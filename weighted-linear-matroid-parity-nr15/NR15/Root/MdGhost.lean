import NR15.Root.MdSortEval
import NR53.CropWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {p : Index} {χ : Fin n → Bool}
  {u₀ : Mem Bool} {κ' : Replace.Packet F}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


def addresses (n : ℕ) (p : Index) (p₀ : Mem ℕ) : Mem ℕ :=
  fun x => p₀ (x/n*n + entry p (x%n))

theorem address_eq (p : Index) (p₀ : Mem ℕ) (k : ℕ) (i : Fin n) :
    addresses n p p₀ (k*n+i.val) = p₀ (k*n+entry p i.val) := by
  simp [addresses,Nat.mod_eq_of_lt i.isLt]
  rw [Nat.mul_comm k n,Nat.mul_add_div (NeZero.pos n),Nat.div_eq_of_lt i.isLt,Nat.add_zero,Nat.mul_comm k n]

namespace Correct
variable (h : Correct n p)
include h
local notation "μ₀" => convert n p κ
local notation "ρ" => h.renumber

theorem note (e : k < κ.1) : point (μ₀) k = back p (point κ k) := by
  unfold Spur.point
  rw [observed e]
  rfl

theorem column (e : k < κ.1) (i : Fin n) :
    (μ₀).2.2 k i.val = κ.2.2 k (ρ i).val := by
  change (tab (fun _ => 0) κ.1 (data n p κ) k) i.val = _
  rw [tab_in _ _ e,data,tab_in _ _ i.isLt]
  rfl

theorem times (e : k < κ.1) :
    lengthAt (orderTag n (μ₀)) k = lengthAt (Γ) k ∧
    beginAt (orderTag n (μ₀)) k = beginAt (Γ) k := by
  change (((μ₀).2.1.2 k).2.2.2.1 = _ ∧ ((μ₀).2.1.2 k).2.2.1 = _)
  rw [observed e]
  exact ⟨rfl,rfl⟩

theorem slots :
    Crop.Slots (ρ).toEmbedding (Γ) (orderTag n (μ₀)) := by
  refine ⟨rfl,fun o v i => h.zone_eq (κ:=κ) v i,fun o v => (h.times (κ:=κ) v).1,
    fun o v => (h.times (κ:=κ) v).2,?_,fun o v i => h.col_eq (κ:=κ) v i⟩
  intro o v j u
  change point κ o = (ρ j).val at u
  change point (μ₀) o = j.val
  rw [h.note (κ:=κ) v,u,h.located,Equiv.symm_apply_apply]

theorem runs (v : Splice.Sound n (κ,D,p₀)) : Runs.Blocks κ.1 (point (μ₀)) D := by
  have b : Runs.Blocks κ.1 (point κ) D := v.blocks
  refine ⟨b.zero,b.last,b.step,?_⟩
  intro k e o l r
  rw [h.note (r.trans_le (b.upper e)),h.note (b.room e),b.same _ e _ l r]

theorem fit (v : Splice.Sound n (κ,D,p₀)) :
    Splice.Sound n (μ₀,D,addresses n p p₀) := by
  have b : Runs.Blocks κ.1 (point κ) D := v.blocks
  refine ⟨rfl,h.runs v,?_⟩
  intro k e o l r i y x w
  change i < n at y
  let j : Fin n := ⟨i,y⟩
  have r₀ : o < κ.1 := r.trans_le (b.upper e)
  change (μ₀).2.2 o j.val ≠ 0 at w
  change j.val ≠ point (μ₀) o at x
  rw [h.column r₀] at w
  rw [h.note r₀] at x
  have a : (ρ j).val ≠ point κ o := by
    intro t
    rw [← t,h.located,Equiv.symm_apply_apply] at x
    exact x rfl
  change addresses n p p₀ (k*n+j.val) = o
  rw [address_eq,h.numbered]
  have t := v.tracks _ e o l r (ρ j).val ((ρ j).isLt.trans_eq v.width.symm) a w
  change p₀ (k*κ.2.1.1+(ρ j).val) = o at t
  rwa [show κ.2.1.1=n from v.width] at t

theorem edge_eq (e : k < κ.1) :
    Height.Edge (orderTag n (μ₀)) k l ↔ Height.Edge (Γ) k l := by
  constructor
  · rintro ⟨i,b,x,u,v,f⟩
    refine ⟨ρ i,(h.zone_eq e i).mp b,x,u,(h.zone_eq (κ:=κ) u i).mp v,?_⟩
    intro t a d g
    exact f _ a d ((h.zone_eq (κ:=κ) (d.trans u) i).mpr g)
  rintro ⟨i,b,x,u,v,f⟩
  obtain ⟨j,rfl⟩ := (ρ).surjective i
  refine ⟨j,(h.zone_eq e j).mpr b,x,u,(h.zone_eq (κ:=κ) u j).mpr v,?_⟩
  intro t a d g
  exact f _ a d ((h.zone_eq (κ:=κ) (d.trans u) j).mp g)

theorem tally_eq (e : k < κ.1) (C : ℕ → Option ℤ) :
    Height.tally (orderTag n (μ₀)) C k = Height.tally (Γ) C k := by
  simp only [Height.tally,Height.linked,h.edge_eq e,(h.times e).1,(h.times e).2]
  congr 2

theorem limited {α' : Spin.Structure (Fin n)}
    (r : Crop.Frame (ρ).toEmbedding α α') (v : Limited (Γ) α Z (Q:ℤ)) :
    Limited (orderTag n (μ₀)) α' (Z.map (ρ).symm) (Q:ℤ) := by
  intro C b
  have x : Chosen (Γ) C α Z := by
    intro k e y z
    obtain ⟨i,a,g⟩ := b k e (fun j u => r.mem.mpr
      (y _ ((h.zone_eq (κ:=κ) e j).mp u))) z
    refine ⟨ρ i,?_,(h.zone_eq (κ:=κ) e i).mp g⟩
    obtain ⟨t,d,rfl⟩ := List.mem_map.mp a
    rwa [Equiv.apply_symm_apply]
  exact (sum_congr rfl (fun i w => h.tally_eq (κ:=κ) (mem_range.mp w) C)).trans_le (v C x)

theorem flagged (e : k < κ.1) :
    Reel.flagged (μ₀) (μ ∘ ρ) k ↔ Reel.flagged κ μ k := by
  constructor
  · rintro ⟨i,x,z⟩
    exact ⟨_,(h.zone_eq e i).mp x,z⟩
  rintro ⟨i,x,z⟩
  obtain ⟨j,rfl⟩ := (ρ).surjective i
  exact ⟨_,(h.zone_eq e j).mpr x,z⟩

theorem depth (v : Splice.Sound n (κ,D,p₀)) (g : Hull.HeightBound κ D μ M) :
    Hull.HeightBound (μ₀) D (μ ∘ ρ) M := by
  have b : Runs.Blocks κ.1 (point κ) D := v.blocks
  intro i
  refine le_trans (card_le_card ?_) (g (ρ i))
  intro k u
  obtain ⟨x,a,c⟩ := mem_filter.mp u
  have e := b.room (mem_range.mp x)
  exact mem_filter.mpr ⟨x,(h.flagged e).mp a,(h.zone_eq e i).mp c⟩

theorem size_eq (e : k < κ.1) : Spur.size n (μ₀) k = Spur.size n κ k := by
  unfold Spur.size
  refine card_bij' (fun i _ => ρ i) (fun j _ => (ρ).symm j) ?_ ?_
    (fun i _ => Equiv.symm_apply_apply _ _) (fun j _ => Equiv.apply_symm_apply _ _)
  · intro i v
    rw [mem_region]
    exact (h.zone_eq e i).mp (mem_region.mp v)
  intro j v
  rw [mem_region,h.zone_eq e,Equiv.apply_symm_apply]
  exact mem_region.mp v

end Correct

end NR15.Root.Match
