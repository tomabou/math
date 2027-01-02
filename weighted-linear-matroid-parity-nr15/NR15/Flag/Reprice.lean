import NR15.Flag.InspectPaid
import NR15.Flag.Terminal

/-! One field-specific implementation is fixed for all invocations.
Its input contains no chosen owner set and no mathematical witness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Inspect
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Front
open NR53.Substitute.Pool NR53.Ordinary NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Branched.Rescan.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Mem Bool}
  {V : Selection t.pairs} {k n h : ℕ} {δ : ℝ}
  {solver : Sparse.Input F → Sparse.Stage F} {issuer : Issuer F}

open Timeline.Track

theorem available (F : Type) [Field F] [DecidableEq F] :
    ∃ solver : Sparse.Input F → Sparse.Stage F, Solves solver := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  obtain ⟨v⟩ := Wide.numerical (δ:=1/4) j (by norm_num)
  exact solver_exists v (by norm_num) (by norm_num)

def execute (F : Type) [Field F] [DecidableEq F] := (available F).choose
theorem solves (F : Type) [Field F] [DecidableEq F] : Solves (execute F) :=
  (available F).choose_spec

def revise (t : Digit.Stage F) (s : Digit.Frame F) (u : Mem Bool) (k : ℕ) :=
  send (execute F) t s u k

variable (a : Allowed t s u k V)
include a

theorem Allowed.repriced (h : t.rows+t.pairs ≤ n)
    (m : Snapshot.Prepared t.array.matrix t.charge (t.read s)) :
    Station.State t (revise t s u k) n := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  exact a.state j (solves F) h m

theorem Allowed.updated :
    t.read (revise t s u k) = {t.read s with marks := align (t.read s).chosen (t.read s).marks V} := by
  rw [← a.marks]
  rfl

theorem Allowed.rebuilt (h : 20*(t.pairs+t.rows) ≤ n) :
    Renew.Fresh (revise t s u k) n := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  exact a.pristine j (solves F) h

variable {Y : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Mem Bool}
  {V₀ : ∀ i, Selection (Y i).pairs} {K H N Q : I → ℕ}

omit a in
theorem paced_reprice (d : 0 < δ) (q : δ ≤ 1/2)
    (g : ∀ i, Allowed (Y i) (X i) (U i) (K i) (V₀ i))
    (r : ∀ i, (Y i).rows ≤ H i * H i) (p : ∀ i, (Y i).pairs+H i*H i ≤ N i)
    (z : ∀ i, Renew.Small (X i) (200*N i)) (b : ∀ i, H i ≤ Q i * Q i) :
    Paced F (fun i => input (Y i) (X i) (U i) (K i))
      (fun i => Digit.bare (revise (Y i) (X i) (U i) (K i)))
      (fun i => price δ (H i) (N i) (Q i) (K i)) (fun i => logFactor (200*N i)) := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  obtain ⟨v⟩ := Wide.numerical j d
  exact run j v d q (solves F) g r p z b

end NR15.Flag.Inspect
