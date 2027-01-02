import NR15.Cone.Approve
import NR15.Cone.Pivot
import NR15.Press.Build
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Flag.Renew NR15.Cedar Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g : ℕ} {o : Root.Output} {grid : Grid F}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
  {H₁ P₁ R₁ Q₁ K₁ : I → ℕ} {B : I → ℝ}


open NR53.Repair.Actual NR15.Tier.Market
def amount (t : Digit.Stage F) (o : Root.Output) := 16*(Crest.changed t o).card + 8

def start (t : Digit.Stage F) (s : Digit.Frame F) (o : Root.Output) (H : ℕ) (grid : Grid F) :=
  route H (page t s (Crest.answer t s o)) grid

def Lift (t : Digit.Stage F) (s : Digit.Frame F) (o : Root.Output) (H : ℕ) (grid : Grid F) :=
  let u := Crest.answer t s o
  let y := Crest.pivot t s o
  ∀ (n : ℕ) [NeZero n] (a : Layout t.pairs (chosen t.rows u.2) n),
    Digit.width y = n → Names a y.1.2.2.1.2.2 →
    Middle.Proper n (Branched.start (warehouse y) 0) →
    Regrade.PartialRead n (Digit.height y) (Branched.start (warehouse y) 0) y.1.2.2.1.2.1
      (Shoal.hits a s.2.1 u.1) (start t s o H grid)

set_option maxHeartbeats 1450000 in
theorem link (m : Crest.Marked t s) (v : Root.Correct t s g o)
    (w₀ : Mast.Clean s) (b₀ : Canonical (warehouse s)) (c₀ : Cedar.Unique (warehouse s))
    (j : Opened (Digit.width s) (Digit.height s) b D N H (Press.base s) s.1.2.2.1.2.1)
    (d : Window.Stored (warehouse s) grid) :
    Permit (page t s (Crest.answer t s o)) N H (amount t o) ∧ Lift t s o H grid := by
  let u := Crest.answer t s o
  have p := Cone.certified (r:=t.rows) (p:=t.pairs) (u:=u) m.stored.full m.stored.ordered w₀ b₀ c₀
    t.bounds.2.2.2.1 (masks t u) (m.permitted v).changes m.prepared.valid m.unique j d.grid
  refine ⟨?_,?_⟩
  · have q := p.1
    have z : Cone.qp (t.read s).chosen (chosen t.pairs u.1) = amount t o := by
      unfold Cone.qp
      rw [show (t.read s).chosen ∆ chosen t.pairs u.1 = Crest.changed t o from v.spent]
      rfl
    rw [← z]
    exact q
  intro n hn a h i k
  have q := p.2 n a h i k
  change Regrade.PartialRead n (Contact.rows (sent (page t s u))) _ _
    (Cone.touch a ((t.read s).chosen ∆ chosen t.pairs u.1)) _ at q
  rw [← m.marks,← (Contact.shape (page t s u)).2] at q
  exact q


end NR15.Firth
