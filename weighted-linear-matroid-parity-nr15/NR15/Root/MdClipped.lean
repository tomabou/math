import NR15.Root.MdSlim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tidy
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
def clip (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool) :=
  trim (((n,(0,0),0,fun _ => false),κ,m) : Lens F) m

abbrev pos (m : Mem Bool) (l : ℕ) := (enumerate m l).2

theorem flag (y : k < idx m κ.1) :
    ((clip n κ m).2.1.2 k) = κ.2.1.2 (pos m κ.1 k) :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) (fun i => κ.2.1.2 (pos m κ.1 i)) y

theorem col (y : k < idx m κ.1) :
    ((clip n κ m).2.2 k) = κ.2.2 (pos m κ.1 k) :=
  tab_in (fun _ => 0) (fun i => κ.2.2 (pos m κ.1 i)) y

theorem zone (y : k < idx m κ.1) :
    Old.area n (clip n κ m) k = Old.area n κ (pos m κ.1 k) := by
  ext i
  change ((clip n κ m).2.1.2 k).2.2.2.2 i.val = true ↔ _
  rw [flag y]
  rfl

theorem flag_exact (p : k < κ.1) (s : m k = true) :
    (clip n κ m).2.1.2 (idx m k) = κ.2.1.2 k := by
  rw [flag (saved_at p s).1,pos,(saved_at p s).2]

theorem col_exact (p : k < κ.1) (s : m k = true) :
    (clip n κ m).2.2 (idx m k) = κ.2.2 k := by
  rw [col (saved_at p s).1,pos,(saved_at p s).2]

theorem zone_exact (p : k < κ.1) (s : m k = true) :
    Old.area n (clip n κ m) (idx m k) = Old.area n κ k := by
  rw [zone (saved_at p s).1,pos,(saved_at p s).2]

local notation "book" => shelf n κ D p₀ m
local notation "view" => clip n κ m
local notation "guide" => Data.thin (book)

section
variable (v : Splice.Sound n (κ,D,p₀))
include v

theorem noted (m : Mem Bool) : Good (shelf n κ D p₀ m) :=
  ⟨v.blocks.zero,v.blocks.last,fun a b => v.blocks.mono a b⟩

theorem blocks :
    Runs.Blocks (clip n κ m).1 (fun o => ((clip n κ m).2.1.2 o).1)
      (Data.thin (shelf n κ D p₀ m)) := by
  have h := noted v m
  have a : pt (guide) (Prod.fst (guide)) = idx m κ.1 := by
    have d := h.record le_rfl
    rw [h.last] at d
    exact d
  have r (k) (u : k < (Prod.fst (guide))) := (h.pair u).2.2.2
  have y (k) (b : k < (Prod.fst (guide))) (o : ℕ) (l : pt (guide) k ≤ o)
      (w : o < pt (guide) (k+1)) :
      ((clip n κ m).2.1.2 o).1 = (κ.2.1.2 (Runs.tip D ((book).names.2 k))).1 := by
    obtain ⟨e,t,f⟩ := h.indices b l w
    have z := t.trans_le (h.upper (h.pair b).1)
    have q : o < idx m κ.1 := f.2 ▸ (saved_at z f.1).1
    rw [flag q]
    exact v.blocks.same _ (h.pair b).1 _ e t
  refine ⟨?_,a,r,?_⟩
  · have e := h.record (Nat.zero_le _)
    rw [h.zero] at e
    exact e
  intro k b o l w
  rw [y k b o l w,y k b (Runs.tip (guide) k) (Nat.le_sub_one_of_lt (r k b)) (Nat.sub_lt
    (lt_of_le_of_lt (Nat.zero_le _) (r k b)) Nat.one_pos)]

theorem trimmed :
    Splice.Sound n (clip n κ m,(shelf n κ D p₀ m).out) := by
  have d := blocks (m:=m) v
  have h := noted v m
  have g : κ.2.1.1 = n := v.width
  refine ⟨rfl,d,?_⟩
  intro k y o l w i b e c
  have u : o < idx m κ.1 := w.trans_le (d.upper y)
  have e₀ : i ≠ (κ.2.1.2 (pos m κ.1 o)).1 := by rwa [← flag (n:=n) u]
  have c₀ : κ.2.2 (pos m κ.1 o) i ≠ 0 := by rwa [← col (n:=n) u]
  obtain ⟨a,r,_,s⟩ := h.indices y l w
  have t : i < κ.2.1.1 := g.symm ▸ (show i < n from b)
  have eq : p₀ ((book).names.2 k * κ.2.1.1+i) = pos m κ.1 o :=
    v.tracks _ (h.pair y).1 _ a r i t e₀ c₀
  rw [g] at eq
  change NR53.Flat.image 0 (book).names.1 n (fun k i =>
    (book).indexed (p₀ ((book).names.2 k*n+i))) (k*n+i) = o
  rw [Nat.mul_comm k,NR53.Flat.read _ _ (show k < (book).names.1 from y) (show i < n from b),eq]
  exact (walk_done m (listed m u).1.le).trans s

end

theorem depth (v : Raw n χ κ D p₀)
    {pick : ℕ → Prop} (s : ∀ k < κ.1, m k = true ↔ pick k)
    (u : ∀ i, #((range D.1).filter (Locates n κ D pick i)) ≤ a)
    (μ : Fin n → Prop) : HeightBound (view) (guide) μ a := by
  intro i
  have h := noted v.sound m
  have b := blocks (m:=m) v.sound
  apply le_trans _ (u i)
  apply card_le_card_of_injOn (book).names.2
  · intro k y
    obtain ⟨e,_,g⟩ := mem_filter.mp y
    have r := mem_range.mp e
    obtain ⟨l,w,q,_⟩ := h.indices r (b.lower r) (b.next r).le
    have d : _ < κ.1 := w.trans_le (h.upper (h.pair r).1)
    exact mem_filter.mpr ⟨mem_range.mpr (h.pair r).1,_,l,w,(s _ d).mp q,
      (Set.ext_iff.mp (zone (n:=n) (κ:=κ) (m:=m) (b.room r)) i).mp g⟩
  intro k e t d y
  exact (enumerate_spec (book).nonempty D.1).inject _
    (mem_range.mp (mem_filter.mp e).1) _ (mem_range.mp (mem_filter.mp d).1) y

end NR15.Root.Tidy
