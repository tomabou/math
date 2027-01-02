import NR15.Tier.WqMove
import NR53.TieLabLiftRestore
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

variable [NeZero n] [NeZero m]


open Wedge.Spin.Crop

structure Extract (x y : Refill.File F) (e : Fin m ↪ Fin n) (b : ℕ) : Prop where
  clip : Back.Clip e (orderTag n x.tape) (orderTag m y.tape) b
  older : ∀ o < b, ∀ i, ¬Selected x n o (e i)
  inside : ∀ o < y.count, ∀ i, Selected x n (b+o) i → i ∈ Set.range e
  endAt : b + y.count ≤ x.count
  fees : ∀ i, x.table.2 (e i).val = y.table.2 i.val
  mono : StrictMono e
  pick : ∀ o < y.count, ∃ i, (x.flags (b+o)).1 = (e i).val

namespace Extract
variable (v : Extract x y e b)
include v

theorem paired (k : ℕ) (w : k < y.count) : Match x y e (b+k) k := by
  refine ⟨v.clip.area _ w,v.inside _ w,?_,(v.clip.time _ w).symm⟩
  intro i
  refine ⟨v.clip.pin _ w i,?_⟩
  intro h
  obtain ⟨j,d⟩ := v.pick _ w
  have t : (y.flags k).1 = j.val := v.clip.pin _ w j d
  rw [Fin.ext (h.symm.trans t)]
  exact d

theorem sync (k : ℕ) (w : k ≤ y.count) : Sync x y e Set.univ (b+k) k :=
  (Sync.initial v.mono (fun i _ => v.fees i) (le_trans (Nat.le_add_right _ _) v.endAt)
    (fun i h j _ => v.older i h j)).shift ((Nat.add_le_add_left w _).trans v.endAt) w
    (fun i h => v.paired _ (h.trans_le w))

theorem vote (g : Rated x n) : Better y m (rank y m) := by
  intro k d j t i f w u
  have a := v.paired k d
  have r := v.sync k d.le
  have z : b+k < x.count := (Nat.add_lt_add_left d _).trans_le v.endAt
  apply (r.high (a:=i) (b₀:=j) (Set.mem_univ _) (Set.mem_univ _)).mp
  apply g.wins _ z _ ((a.pin j).mpr t) _ ((a.area i).mp f)
  · rw [r.price i (Set.mem_univ _),r.price j (Set.mem_univ _),w]
  have u₁ : (orderTag n x.tape).col (b+k) (e i) = x.vectors (b+k) (e i).val :=
    rectangle_in x.vectors z (e i).isLt
  have u₂ : (orderTag m y.tape).col k i = y.vectors k i.val :=
    rectangle_in y.vectors d i.isLt
  rwa [← u₁,← v.clip.row k d i,u₂]

theorem rated (g : Rated x n) : Rated y m := by
  have z := v.vote g
  refine ⟨?_,z,?_⟩
  · refine ⟨fun _ _ => order_inj _ _ _,fun _ c _ _ v => order_eq c v,fun _ c _ _ => order_ne c,?_⟩
    intro k d j t i f w u
    obtain ⟨a,b⟩ := z k d j t i f w u
    refine ⟨a,fun e => ⟨(b e).1,fun h => (b e).2 ?_⟩⟩
    exact iff_of_false (mt (b e).1 h) h
  intro k d
  obtain ⟨j,p⟩ := v.pick k d
  have u : (y.tape.2.1.2 k).1 = j.val := v.clip.pin _ d j p
  change (y.tape.2.1.2 k).1 = _
  simp [pin,u,j.isLt]

end Extract
end NR15.Vote
