import NR15.Flag.WaveNames

/-! Billing one bank of masked probes. The filter scans exactly
the global number of rows, no matter how narrow the interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Wave
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v a b c : ℕ} {δ : ℝ}


abbrev Port (F : Type) := (Patch.Scene F × ℕ) × Bank F × Grid F
def incoming (p : Port F) := Patch.first p.1.1 + Patch.steps p.1.1
def active (p : Port F) := ids p.2.1 (incoming p) p.1.2
def call (p : Port F) : Patch.Request F :=
  ((p.1.1,p.2.1.2),active p,p.2.2)
def result (p : Port F) := Patch.invoke (call p)

def Sends (δ : ℝ) (p : Port F) (Y : Grid F) (u : ℝ) :=
  (p.2.1.1:ℝ) ≤ u ∧ ∃ b, Patch.service δ (call p) Y b ∧ b ≤ u

variable {x : ι → Port F} (h : Budget T) (w : ∀ i, ((x i).2.1.1:ℝ) ≤ T i)

include h w in
theorem paid_call : Paid F x (call ∘ x) T := by
  have b := Fixed.var (F:=F) (X:=Port F)
  have d : Fixed F (fun x : Port F × ℕ =>
    chosen x.1.2.1 (incoming x.1) x.1.1.2 x.2) := by unfold chosen; circuit
  exact (((b.fst.fst.pair b.snd.fst.snd).paid x h).pair
    ((Fixed.enumerate b.snd.fst.fst d x h w).pair (b.snd.snd.paid x h)))

theorem floor (p : 0 < δ) {x : Port F} {Y : Grid F} {u : ℝ} (g : Sends δ x Y u) : 1 ≤ u := by
  obtain ⟨_,b,⟨_,R,K,_,m⟩,q⟩ := g
  exact ((Script.billed p).trans' (le_add_of_nonneg_left (by positivity))).trans (m.trans q)

theorem paid_sends (p : 0 < δ) : Bill F (Sends (F:=F) δ) := by
  apply Bill.uniform
  intro I a b T q
  choose u e y using fun i => (q i).2
  exact (paid_call (fun i => floor p (q i)) (fun i => (q i).1)).seq
    (((Patch.paid p).paid e).mono y)

end NR15.Flag.Ordered.Bottom.Pass.Wave
