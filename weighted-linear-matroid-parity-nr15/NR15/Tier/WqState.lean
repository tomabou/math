import NR15.Tier.WqOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Z : Set (Fin m)}


structure Match (x y : Refill.File F) (e : Fin m ↪ Fin n) (k l : ℕ) : Prop where
  area : ∀ i, Selected y m l i ↔ Selected x n k (e i)
  span : ∀ j, Selected x n k j → j ∈ Set.range e
  pin : ∀ i, (x.flags k).1 = (e i).val ↔ (y.flags l).1 = i.val
  len : (x.flags k).2.2.2.1 = (y.flags l).2.2.2.1

structure Sync (x y : Refill.File F) (e : Fin m ↪ Fin n) (Z : Set (Fin m)) (k l : ℕ) : Prop where
  price : ∀ i ∈ Z, x.price n k (e i) = y.price m l i
  size : ∀ i ∈ Z, extent x n (e i) k = extent y m i l
  fave : ∀ i ∈ Z, favored x n (e i) k ↔ favored y m i l
  rel : ∀ i ∈ Z, ∀ j ∈ Z, rank x n k (e i) ≤ rank x n k (e j) ↔
    rank y m l i ≤ rank y m l j

theorem Match.card (v : Match x y e k l) :
    {i | Selected x n k i}.ncard = {i | Selected y m l i}.ncard := by
  have c : {i | Selected x n k i} = e '' {i | Selected y m l i} := by
    ext i
    constructor
    · intro t
      obtain ⟨i,rfl⟩ := v.span _ t
      exact ⟨i,(v.area _).mpr t,rfl⟩
    rintro ⟨j,h,rfl⟩
    exact (v.area _).mp h
  rw [c,Set.ncard_image_of_injective _ e.injective]

theorem Match.wide (v : Match x y e k l) (i) :
    IndexStack.wide (e i) {j | Selected x n k j} ↔ IndexStack.wide i {j | Selected y m l j} := by
  constructor
  · rintro ⟨j,h,s,t,b,c,d⟩
    obtain ⟨j,rfl⟩ := v.span _ s
    obtain ⟨h,rfl⟩ := v.span _ t
    exact ⟨j,h,(v.area _).mpr s,(v.area _).mpr t,mt (congrArg e) b,
      mt (congrArg e) c,mt (congrArg e) d⟩
  rintro ⟨j,h,s,t,b,c,d⟩
  exact ⟨_,_,(v.area _).mp s,(v.area _).mp t,mt (fun h => e.injective h) b,
    mt (fun h => e.injective h) c,mt (fun h => e.injective h) d⟩

theorem price_succ (x : Refill.File F) (k : ℕ) (i : Fin n) :
    x.price n (k+1) i = if Selected x n k i then
      if (x.flags k).1 = i.val then x.price n k i + (x.flags k).2.2.2.1
        else x.price n k i - (x.flags k).2.2.2.1 else x.price n k i := by
  change (x.write i.val k (x.cell i.val k)).2.1 = _
  by_cases g : Selected x n k i
  · rw [ite_eq_left g]
    change (x.flags k).2.2.2.2 i.val = true at g
    simp only [File.write,File.price,g,ite_true,decide_eq_true_eq,eq_comm (a:=i.val)]
  rw [ite_eq_right g]
  exact congrArg (fun c => c.2.1) (Refill.skipped g)

theorem Sync.start [NeZero n] [NeZero m] (s : StrictMono e) (a : ∀ i ∈ Z, x.table.2 (e i).val = y.table.2 i.val) :
    Sync x y e Z 0 0 := by
  refine ⟨a,fun _ _ => rfl,fun _ _ => Iff.rfl,?_⟩
  intro i _ j _
  rw [rank_zero,rank_zero,rank_zero,rank_zero]
  exact s.le_iff_le

theorem Sync.high {b₀ : Fin m} (h : Sync x y e Z k l) (u : a ∈ Z) (v : b₀ ∈ Z) :
    High x k (e a) (e b₀) ↔ High y l a b₀ := by
  simp only [High,h.size _ u,h.size _ v,h.fave _ u,h.fave _ v,h.rel _ u _ v]

end NR15.Vote
