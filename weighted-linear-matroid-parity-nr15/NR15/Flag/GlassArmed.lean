import NR15.Flag.StrokeArmed
import NR53.UncutResetValid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}


open NR53.Packing NR53.Skew.Hubs

open NR53.Front.Look
variable {base : Mem ℕ}
variable {U : Grid F}


open NR15.Flag.Stroke NR15.Flag.Glass.Tally NR53.Phys.Uncut

def assigned (X : Desk F) (U : Grid F) : RankedGrid F :=
  (Restart.framed X.file.width X.file.rows X.mark U,Tally.final X.file.width X.file)

namespace Open
variable (v : Open X U e c r π τ Q A₀ A K f G)
include v

theorem board : Board (topForm A A₀) r X.start U K (mat A₀) := by
  refine ⟨Deck.rect v.live v.roots.alt v.roots.graded v.read,?_⟩
  rw [(Phys.printed (z:=X.start) v.stack.root.data).1,(Phys.printed (z:=X.start) v.stack.root.data).2]
  exact v.uncut

theorem depth (i : Fin n) : TrueDepth (piles n X.start i) := by
  rw [show piles n X.start i = X.file.pile n X.file.count i from v.live.tower i]
  exact (v.live.past i).1

theorem armed (q : Vote.Rated X.file n)
    (st : StatusAt X.file X.file.count c.full) (u : AxisPolicyAt X.file X.file.count c.full τ) :
    Armed n (topForm A A₀) r X.launch (assigned X U) := by
  have z : Restitch.Numbered X.file n (assigned X U).2 := by
    change Restitch.Numbered X.file n (Tally.final X.file.width X.file)
    rw [v.live.size]
    exact numbered q
  refine ⟨⟨K,mat A₀,v.board.data,?_,?_⟩,v.layered st,v.depth,z.num,v.advice u z⟩
  · intro i
    change framed X.file.width X.file.rows X.mark U 0 (i.val+1) = X.mark i.val
    rw [framed,v.live.size,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)]
    simp
  intro i j h
  change i.val < X.file.rows at h
  change framed X.file.width X.file.rows X.mark U (i.val+1) (j.val+1) = K i j
  rw [framed,v.live.size,rectangle_in _ (Nat.succ_lt_succ h) (Nat.succ_lt_succ j.isLt)]
  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  exact v.board.rect.2.2 i j h

end Open

def crate (X : Desk F) : Package F := (X.file,X.addr,X.mark)

theorem frame_le (X : Desk F) : frameCost (crate X) ≤ X.total := by
  refine le_trans ?_ X.pack.row_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_add_one]
  exact le_trans (Nat.cast_le.mpr (show X.file.width+1 ≤ X.pack.width+X.pack.tape.1+2 by
    change X.pack.width+1 ≤ _
    omega)) (le_mul_of_one_le_right (by positivity) (by simp))

theorem assigned_paid (a : ι → Desk F × Grid F) (e : ∀ i, (a i).1.pack.Good) :
    Paid F a (fun i => assigned (a i).1 (a i).2) (fun i => (a i).1.total) := by
  have y := Paid.input (F:=F) (a:=a) (T:=fun i => (a i).1.total)
  have u := y.fst.fst.seq (paid_pack _)
  have w : Paid F a (fun i => crate (a i).1) (fun i => (a i).1.total) := u.fst.pair y.fst.snd
  exact ((w.pair y.snd).seq ((pay_frame _ _).mono (fun i => frame_le _))).pair
    (y.fst.seq (paid_final _ e))

end NR15.Flag.Glass
