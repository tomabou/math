import NR15.Flag.Sight

/-! The pivot tape and all suffix maps cost one linear pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Sight
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}


abbrev Site (F : Type) := Fold.Panel F × ℕ
def times (x : Site F) := Fold.Panel.order x.1 x.2
def size (x : Site F) := (times x).1
def slot (x : Site F) (t : ℕ) := (times x).2 t
def tape (x : Site F) : Ids :=
  (size x,tab 0 (size x) (fun i => Bottom.pivot (x.1,slot x i)))
def table (x : Site F) := future (tape x)

theorem paid_future {a : ι → Ids} (h : Budget T) (q : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (future ∘ a) T := by
  have e : Fixed F first := by unfold first; circuit
  have g : Fixed F (fun v : (Ids × ℕ) × File => tick v.1.1 v.1.2 v.2) := by
    unfold tick; circuit
  exact (Fixed.var.fst.payScan e g a h q).snd

theorem paid_table {a : ι → Site F} (h : Budget T) (q : ∀ i, (size (a i):ℝ) ≤ T i) :
    Paid F a (table ∘ a) T := by
  have g : Fixed F (fun x : Site F × ℕ => Bottom.pivot (x.1.1,slot x.1 x.2)) := by circuit
  have e : Fixed F (size (F:=F)) := by unfold size; circuit
  have f : Paid F a (tape ∘ a) T :=
    (e.paid a h).pair (e.payTab (Fixed.num 0) g a h q)
  exact f.seq (paid_future h q)

end NR15.Flag.Ordered.Bottom.Pass.Sight
