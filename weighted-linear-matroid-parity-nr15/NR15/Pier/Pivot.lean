import NR15.Current.Carry
import NR15.Root.HiPress
import NR15.Firth.Seal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pier

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
  {a₀ : Body F} {r p : ℕ} {J K : Selection p} {S T : Selection r}


open NR15.Root.High.Glide NR15.Current
theorem pivot (a : Crest.Marked t s) (q : Root.Correct t s g o)
    (o₀ : Mast.Clean s) (u₀ : Canonical (warehouse s)) (c₀ : Cedar.Unique (warehouse s))
    (w : Meter.tall (scale t s j) H (poles s))
    (p : Press.Ready δ t s (Crest.answer t s o) k G N D) (e : 13*(Digit.width s+1) ≤ N) :
    let y := Crest.pivot t s o
    Meter.tall (scale t y (j+1)) H (poles y) ∧
      load t y (j+1) ≤ load t s j +
        Current.penalty (scale t s j) (Digit.width s) H (2*#(Crest.changed t o)) := by
  let u := Crest.answer t s o
  let y := Crest.pivot t s o
  let : NeZero (Digit.width s) := Crest.width_pos a.stored
  let : NeZero (Digit.width y) := Crest.width_pos (t:=t) (a.permitted q).stored
  obtain ⟨b₁,v⟩ := Firth.prepare p e
  have b := (resumes a.stored.full a.stored.ordered (Renew.masks t u) p.allowed.changes).2.2.2
  have r : Current.Next (scale t s j) (scale t y (j+1)) (Digit.width s) (Digit.width y) := by
    refine Current.next rfl ?_ b.2 b.1
    change 2*wide t*threshold t j + 2*wide t ≤ 2*wide t*threshold t (j+1)
    rw [threshold,threshold,← Nat.add_assoc,Nat.mul_succ]
  have f := arrive (n:=Digit.width s) (m:=Digit.width y) (r:=t.rows) (p:=t.pairs) (P:=scale t s j) (P':=scale t y (j+1))
    a.stored.full a.stored.ordered o₀ u₀ c₀ rfl rfl (Renew.masks t u) p.allowed.changes r
    rfl rfl a.sums v.trace w
  rw [show (t.read s).chosen ∆ chosen t.pairs u.1 = Crest.changed t o from q.spent] at f
  exact f


end NR15.Pier
