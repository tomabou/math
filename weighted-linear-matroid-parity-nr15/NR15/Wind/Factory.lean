import NR15.Wind.Local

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

open NR15
theorem Focus.hot_wins_copy (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j = true)
    (u : Restitch.Ordering D.file n (Glue.order D.file n)) (win : Vote.Better D.file n (Glue.order D.file n))
    (p : k < offsetSize (hot_shift solver D) b γ) :
    let y := hot_nextPage n solver D
    Glue.firstPlace y n (Glue.order y n) (hot_shift solver D b+k) := by
  have z := f.hot_cover (solver:=solver)
  rw [f.hot_large s] at z
  rw [f.hot_length,f.hot_large s,f.copied.2] at p
  refine Glue.won_copied (y:=hot_nextPage n solver D) (f.ready.old_part f.root)
    (z.copy f.copied.1) ?_ u win ?_ p
  · rw [← f.copied.2]
    exact z.room
  intro i w
  obtain ⟨t,r,_⟩ := f.hot_idle issuer g s i w
  exact ⟨f.ready.old_unused f.root i w,f.ready.hot_new_unused issuer g f.root i w,r.trans t.symm⟩


theorem Focus.hot_wins_local (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) (s : D.cool j ≠ true)
    (u : Glue.RowFirst n D.lit) (p : k < offsetSize (hot_shift solver D) b γ) :
    let y := hot_nextPage n solver D
    Glue.firstPlace y n (Glue.order y n) (hot_shift solver D b+k) := by
  obtain ⟨r,h⟩ := f.hot_stored issuer g s
  have m : StrictMono e := Glue.ranked_order u D.width f.ready.width f.order
  refine Glue.won_pushed (x:=page (solver (localInput D j))) (y:=hot_nextPage n solver D)
    r.tape (f.hot_trace issuer g).2.pins m (f.hot_ordered issuer g) (f.local_votes issuer g) ?_ (p.trans_eq h)
  intro i
  exact ⟨f.ready.hot_new_unused issuer g f.root _ (active e f.full.size i),(r.prices i).symm⟩


theorem Prepared.hot_wins (t : Prepared D book α J side) (issuer : Issuer F)
    (g : HotSolves solver) (u : Glue.RowFirst n D.lit)
    (v : Restitch.Ordering D.file n (Glue.order D.file n)) (win : Vote.Better D.file n (Glue.order D.file n)) :
    let y := hot_nextPage n solver D
    Vote.Better y n (Glue.order y n) := by
  dsimp only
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
  · exact f.hot_wins_copy issuer g d v win p
  exact f.hot_wins_local issuer g d u p


end NR53.Repair.Actual.Forest.Review
