import NR15.Cascade.Track

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}


theorem Full.area {a : Return δ k x} {key : Mem ℕ} {u l : ℕ} {v : ℝ}
    (f : Full a key u v l) : Transmit.Area (wide₁ x) (rank₁ x) v := by
  have w := (Bay.room x).wide
  have y : (wide₁ x:ℝ) ≤ v := (Nat.cast_le.mpr (by omega : wide₁ x ≤ fund x)).trans f.space
  have h := (Bay.room x).rank
  refine ⟨y,(Nat.cast_le.mpr a.later.rows).trans y,?_⟩
  apply le_trans _ f.reading
  unfold readPrice Bar.charge
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  exact Nat.mul_le_mul (by omega) (by omega)

variable (pf : ∀ i, Bay.Proof (A i) (B i) (U i))
  (r : ∀ i, Full (A i) (B i) (U i) (T i) (E i)) (w : 0 < δ)
include pf r w

theorem ascend :
    Paced F (instanceIn X) (fun i => (A i).ascent (B i)) T E :=
  ((incoming pf r w).pair (combined (fun i => (r i).toFits) w).snd.snd.fst).thenPaid
    (Cascade.paid_forward w (fun i => (r i).first) (fun i => (pf i).forward) _)

theorem pass :
    Paced F (instanceIn X) (fun i => (A i).exchange (B i)) T E := by
  have s := fun i => (r i).toFits
  have d := (open_stem s w).snd.snd.fst.fst
  have g := (slips s w).thenPaid ((Snow.pay_tags (fun i => (A i).skin)
    (x:=fun i => (A i).q.out.1) (fun i => (A i).read)).mono (fun i => (r i).last))
  have e := d.pair (g.pair (ascend pf r w))
  exact e.thenPaid (Transmit.pay_cross (budget s) Paid.input.fst.fst Paid.input.fst.snd
    Paid.input.snd.fst Paid.input.snd.snd (fun i => (r i).area))

theorem returned :
    Paced F (instanceIn X) (fun i => (A i).returnGrid (B i)) T E := by
  have s := (outgoing pf r w).pair (pass pf r w)
  have d := s.thenPaid (Cascade.paid_rewind w (fun i => (r i).second) (fun i => (pf i).backward)
    (fun i => (pf i).blocks) (fun i => (r i).third) _)
  exact physical (fun i => (r i).toFits) w d.fst


end NR15.Jet
