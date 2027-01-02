import NR15.Port.Idle
import NR15.Port.Depart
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

def fromThin (u : ArchiveIn F) : Operand F :=
  (u.1.2.1.2.1,((u.2.1,(u.1.1.1.2.2,u.2.2.1.2),fun _ _ => 0),u.1.2.2,
    fun _ => false,fun _ _ => 0))

theorem fixed_fromThin : Fixed F (fromThin (F:=F)) := by circuit

theorem pay_solo (p : 0 < δ) (c : ∀ i, Polished (T i) (X i)) :
    Paid F (fun i => (T i).record (X i))
      (fun i => ((press (X i)).1,shortOutput (solo (X i)))) (fun i => Renew.time δ (T i) (X i)) := by
  let a := fun i => solo (X i)
  let r := fun i => Renew.time δ (T i) (X i)
  have h : Budget r := fun i => (c i).toState.stay.one p
  have d := paid_sparseInput p c
  have w (i) : Pages.OpenInput (a i).1 (a i).2 [] := (c i).openInput
  have k := fun i => (c i).storage
  have e := fun i => (c i).idle_time p
  have q := survey_paid_from_piles p a (fun _ => []) w (fun i => pileAt (X i))
    (fun i => roof (X i)) (fun i => (k i).1) (fun i => (k i).2)
  have y := survey_guide_from_piles p a (fun _ => []) w (fun i => pileAt (X i))
    (fun i => roof (X i)) (fun i => (k i).1) (fun i => (k i).2)
  have s := (d.thenFixed fixed_fromThin h).pair Paid.input.snd.fst.snd.snd.fst.snd
  have u := s.seq (q.mono e)
  exact d.fst.snd.pair (u.fst.pair (u.snd.pair (s.seq (y.mono e))))


end NR15.Port
