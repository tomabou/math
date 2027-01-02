import NR15.Tier.SrSplice
import NR53.TieLabGlueFinal

/-! Restore the ordering invariant for the changed-component splice.
An unchanged component retains all its relative tie comparisons. -/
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

open Branched.Rescan.Renew

section

def hot_nextPage (n : ℕ) (solver : Sparse.Input F → Sparse.Stage F) (D : Data F) :=
  emptyPage n 0 (fun _ => 0) (hot_output solver D).2.1 (hot_output solver D).1.1

namespace Prepared
variable (t : Prepared D book α J side)
include t


theorem hot_new_part (issuer : Issuer F) (g : HotSolves solver) (u : Root α 0 γ b)
    (h : k < offsetSize (hot_shift solver D) b γ) :
    ∀ i, Selected (hot_nextPage n solver D) n (hot_shift solver D b+k) i → i ∈ γ.zone := by
  by_cases z : γ.nodes = 0
  · simp [offsetSize,z] at h
  have w := t.hot_partitioned issuer g _ _ u
  rw [Ticket,ite_eq_right z] at w
  rcases w with ⟨_,c,v⟩|⟨_,_,_,_,_,_,_,a,_,_,s,l⟩
  · intro i p
    rw [v] at h
    exact (t.old_part u).inside k h i (((c k h).area i).mp p)
  intro i p
  rw [a.size]
  exact s.tape.internal k (h.trans_eq l.symm) i p

end Prepared

end

/-! Before each root starts, all its fees and relative order are unchanged in both archives. -/
namespace Prepared
variable (t : Prepared D book α J side)

include t


theorem hot_new_unused (issuer : Issuer F) (g : HotSolves solver) (u : Root α 0 γ b)
    (i : Fin n) (p : i ∈ γ.zone) :
    Glue.unused (hot_nextPage n solver D) i (hot_shift solver D b) := by
  intro k h z
  have v := t.hot_maps (solver:=solver)
  have e : k < hot_shift solver D (0+α.nodes) :=
    h.trans_le (v.1 ((Nat.le_add_right _ _).trans u.limits.2))
  obtain ⟨ω,d,r,_,y,w⟩ := Glue.root_at_image (v.2.1.trans_le (Nat.zero_le k)) e
  obtain ⟨m,a,l⟩ := Glue.root_number y w
  rw [l] at z
  have q := t.hot_new_part issuer g r a i z
  rw [← (u.unique_axis t.tagged.apart r p q).2] at y
  exact h.not_ge y

end Prepared
/-! Read the two witness forms for a copied or regenerated complete component. -/

theorem Focus.hot_order_copy (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j = true)
    (u : Restitch.Ordering D.file n (Glue.order D.file n))
    (p : k < offsetSize (hot_shift solver D) b γ) :
    let y := hot_nextPage n solver D
    Glue.tests y n (Glue.order y n) (hot_shift solver D b+k) := by
  have z := f.hot_cover (solver:=solver)
  rw [f.hot_large s] at z
  rw [f.hot_length,f.hot_large s,f.copied.2] at p
  refine Glue.copied (y:=hot_nextPage n solver D) (f.ready.old_part f.root)
    (z.copy f.copied.1) ?_ u ?_ p
  · rw [← f.copied.2]
    exact z.room
  intro i w
  obtain ⟨t,r,_⟩ := f.hot_idle issuer g s i w
  exact ⟨f.ready.old_unused f.root i w,f.ready.hot_new_unused issuer g f.root i w,r.trans t.symm⟩


theorem Focus.hot_stored (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j ≠ true) :
    let y := solver (localInput D j)
    Saved e y (fun i => (hot_output solver D).2.1 i.val) (hot_output solver D).1.1
      (hot_shift solver D b) (hot_output solver D).2.2 ∧
      offsetSize (hot_shift solver D) b γ = (page y).count := by
  have h := (f.hot_trace issuer g).2
  have z := f.hot_cover (solver:=solver)
  have y := f.hot_length (solver:=solver)
  rw [f.hot_solve s] at z y
  exact ⟨h.saved f.order z (fun i => f.hot_read issuer g s _ (active e f.full.size i)),
    y.trans (h.length (n:=n) (v:=D.ids j) (w:=D.mark j))⟩

/-! The physical splice obeys the full stable tie-breaking order on every record. -/

theorem Focus.hot_order_local (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j ≠ true)
    (u : Glue.RowFirst n D.lit) (p : k < offsetSize (hot_shift solver D) b γ) :
    let y := hot_nextPage n solver D
    Glue.tests y n (Glue.order y n) (hot_shift solver D b+k) := by
  obtain ⟨r,h⟩ := f.hot_stored issuer g s
  have m : StrictMono e := Glue.ranked_order u D.width f.ready.width f.order
  refine Glue.pushed (x:=page (solver (localInput D j))) (y:=hot_nextPage n solver D)
    r.tape (f.hot_trace issuer g).2.pins m (f.hot_ordered issuer g) ?_ (p.trans_eq h)
  intro i
  exact ⟨f.ready.hot_new_unused issuer g f.root _ (active e f.full.size i),(r.prices i).symm⟩


theorem Prepared.hot_ordered (t : Prepared D book α J side) (issuer : Issuer F)
    (g : HotSolves solver) (u : Glue.RowFirst n D.lit)
    (v : Restitch.Ordering D.file n (Glue.order D.file n)) :
    let y := hot_nextPage n solver D
    Restitch.Ordering y n (Glue.order y n) := by
  apply (Glue.default_rank _ _).finish
  intro k h
  have m := t.hot_maps (solver:=solver)
  have w : k < hot_shift solver D (0+α.nodes) := by
    rw [Nat.zero_add,← t.size,m.2.2]
    exact h
  obtain ⟨γ,b,r,z,a,l⟩ := Glue.root_at_image (m.2.1.trans_le (Nat.zero_le k)) w
  obtain ⟨j,e,f⟩ := t.at_root r z
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  obtain ⟨c,p,rfl⟩ := Glue.root_number a l
  by_cases d : D.cool j = true
  · exact f.hot_order_copy issuer g d v p
  exact f.hot_order_local issuer g d u p

end NR53.Repair.Actual.Forest.Review

