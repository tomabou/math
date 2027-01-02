import NR15.Tier.SrBatch

/-! Every paid owner contains a changed axis. The witness sets are
disjoint, so the total number of changed axes in local jobs is at most
twice the number of changed real pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

namespace Data

def changed (D : Data F) := (range D.width).filter fun i => D.file.table.2 i ≠ D.init i

def delta (D : Data F) (j : ℕ) := D.changed.filter fun i => D.mark j i = true

def demand (D : Data F) (j : ℕ) := (D.delta j).card

theorem changed_mem :
    i ∈ D.changed ↔ i < D.width ∧ D.file.table.2 i ≠ D.init i := by
  rw [changed,mem_filter,mem_range]

theorem delta_mem :
    i ∈ D.delta j ↔ i < D.width ∧ D.file.table.2 i ≠ D.init i ∧ D.mark j i = true := by
  rw [delta,mem_filter,changed_mem,and_assoc]

theorem demand_pos (u : j ∈ D.active) : 0 < D.demand j := by
  have g := (active_mem.mp u).2
  unfold cool at g
  rw [ne_eq,still] at g
  push Not at g
  obtain ⟨i,a,b,c⟩ := g
  exact card_pos.mpr ⟨i,delta_mem.mpr ⟨a,c,b⟩⟩

end Data

theorem Ready.deltas (q : Ready D) : (D.active : Set ℕ).PairwiseDisjoint D.delta := by
  obtain ⟨_,_,n,_,_,_,_,_,_,t⟩ := q
  intro j a k b d
  apply disjoint_left.mpr
  intro i u v
  have x : i < n := t.width ▸ (Data.delta_mem.mp u).1
  have y := t.apart (Data.active_mem.mp a).1 (Data.active_mem.mp b).1 d
  exact Finset.disjoint_left.mp y (show (⟨i,x⟩ : Fin n) ∈ widthSet n (D.mark j) from
    mem_filter.mpr ⟨mem_univ _,(Data.delta_mem.mp u).2.2⟩)
    (mem_filter.mpr ⟨mem_univ _,(Data.delta_mem.mp v).2.2⟩)

theorem Ready.demand (q : Ready D) : ∑ j ∈ D.active, D.demand j ≤ D.changed.card := by
  unfold Data.demand
  rw [← card_biUnion q.deltas]
  exact card_le_card fun i h => by
    obtain ⟨j,_,u⟩ := mem_biUnion.mp h
    exact (mem_filter.mp u).1

theorem Ready.count_active (q : Ready D) : D.active.card ≤ D.changed.card := by
  calc
    _ = ∑ _j ∈ D.active, 1 := by simp
    _ ≤ ∑ j ∈ D.active, D.demand j := sum_le_sum fun _ h => Data.demand_pos h
    _ ≤ _ := q.demand

end NR53.Repair.Actual.Forest.Review

namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h d k : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {S : Selection r} {book : Layout p S n} {v : Addr} {X : Tableau F}
  {L : Prices r h} {c : Fin p → ℤ} {J Z Y V : Selection p}
  {α β : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {i j : Fin p} {x : Fin n} {b : Bool}
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {A : Mat F r p} {l : Answer} {w : Fin p → ℤ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F} {δ : ℝ} {E : ℕ}
variable {B : Batch F}



def Batch.changed (B : Batch F) (p : ℕ) :=
  chosen p B.input.old ∆ chosen p B.input.next

theorem Valid.changed (t : Valid B book α q A c L J V l) :
    B.run.changed.card ≤ 2*(B.changed p).card := by
  let f := fun x : Fin p × Bool => (book.leg x).val
  let s := B.changed p ×ˢ (univ : Finset Bool)
  have u : B.run.changed ⊆ s.image f := by
    intro i a
    obtain ⟨i₀,i₁⟩ := Review.Data.changed_mem.mp a
    have e : B.run.width = n := t.size
    let x : Fin n := ⟨i,e ▸ i₀⟩
    change B.input.fees x.val ≠ (B.input.fill B.pairs).2.2 x.val at i₁
    rw [t.count] at i₁
    obtain ⟨j,z,b,g⟩ := changed_leg t.holds.names i₁
    exact mem_image.mpr ⟨(j,b),mem_product.mpr ⟨z,mem_univ _⟩,congrArg Fin.val g.symm⟩
  refine (card_le_card u).trans (card_image_le.trans ?_)
  simp [s,mul_comm]

theorem Valid.observed (t : Valid B book α q A c L J V l) : B.changed p ⊆ V := by
  intro i h
  unfold Batch.changed at h
  rw [t.adjust] at h
  simp only [mem_symmDiff,align,mem_union,mem_sdiff,mem_inter] at h
  tauto

theorem Valid.total [NeZero n] (t : Valid B book α q A c L J V l) :
    ∑ j ∈ B.run.active, B.run.demand j ≤ 2*V.card := by
  exact t.prepared.ready.demand.trans
    (t.changed.trans (Nat.mul_le_mul_left _ (card_le_card t.observed)))

end NR53.Branched.Rescan.Renew.Raise
