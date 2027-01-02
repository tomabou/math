import NR15.Port.Issue
import NR53.WideLabSurveySpotCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Front
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag NR15.Flag.Renew Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {n p h m d j k b N H : ℕ}
  {T : I → Stage F} {X : I → Digit.Frame F} {U : I → ℝ}

def solo (x : Digit.Frame F) : Operand F := idle (Digit.width x) (press x).1 (press x).2
def sheetAt (t : Stage F) (x : Digit.Frame F) := page t x x.1.1
def pileAt (x : Digit.Frame F) := (Digit.skin x.1.2.2.1.1).2
def roof (x : Digit.Frame F) := Roll.depth (unroll x.1.2.2.1.1)

theorem Polished.storage (c : Polished t x) :
    Uses (solo x).2.width (solo x).2.1 (pileAt x) ∧
    Bounded (pileAt x) (solo x).2.width (roof x) := by
  let y := sheetAt t x
  have a : Backed y := c.toState.stay.supported.ready
  have b := control_backed a
  rw [Backed,control_normal] at b
  exact b.2

theorem Polished.idle_time (c : Polished t x) (p : 0 < δ) :
    archiveBill δ (solo x) 0 (roof x) ≤ Renew.time δ t x := by
  have a := c.toState.stay
  let y := sheetAt t x
  have g := a.supported.ready.1
  have h := fieldsFit (by linarith : 2 ≤ 9/4+δ) g.1
  have e : pressTime δ y ≤ Renew.time δ t x := (after_room p g).1.trans (a.billing p).time
  have q : (Bands.rowSet (solo x).2.width (solo x).1).card = Digit.height x :=
    c.extracted.2.2.1
  have l : archiveBill δ (solo x) 0 (roof x) ≤
      sparsePrice δ (compileJob (normInput y)).width (tickets y.1) (Digit.height x)
        (2*Digit.height x) (ceiling y) :=
    price_mono p le_rfl (direct_size y.1 y.2.2) q.le (Nat.zero_le _) le_rfl
  exact l.trans ((le_add_of_nonneg_of_le (zero_le_one.trans (open_bounds y).1)
    (le_add_of_nonneg_left (zero_le_one.trans h.1))).trans e)

theorem paid_sparseInput (p : 0 < δ) (c : ∀ i, Polished (T i) (X i)) :
    Paid F (fun i => (T i).record (X i))
      (fun i => sparseInput (sheetAt (T i) (X i))) (fun i => Renew.time δ (T i) (X i)) := by
  have a := fun i => (c i).toState.stay
  have w := read_page p a
  have k := (control_input (fun i => sheetAt (T i) (X i)) (fun i => (a i).supported.runs)).mono
    (fun i => ((a i).prices p).1)
  exact (Paid.input.pair Paid.input.snd.fst.fst).seq (w.seq k)


end NR15.Port
