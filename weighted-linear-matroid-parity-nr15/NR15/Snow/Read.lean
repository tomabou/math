import NR15.Snow.Station

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Snow


open NR53 NR53.Front NR53.Phys NR53.Phys.Uncut NR53.Branched
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched.Rescan.Renew NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k d : ℕ}
  {m j Q : I → ℕ} {o : I → Raise.Done F} {l : I → Mem ℕ}
  {V : I → Grid F} {U : I → ℝ} {out : Raise.Done F} {t : ℝ}


def trunk (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) :=
  deck (folio n d labels out) 0 (fun _ _ => 0)

def drawer (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) (v : Grid F) :=
  let z := Uncut.thin (trunk n d labels out)
  Frost.embed z (Journal.levels n z,v)

variable (g : ∀ i, FormReady (m i) (j i) (o i))
    (f : ∀ i, tax (m i) (j i) (o i) ≤ U i)

include g f

theorem pay_cache (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i => Fast.cache (station (m i) (j i) (l i) (o i)).1 (indexes (m i) (j i) (o i))) U :=
  (pay_station g f l).seq ((Fast.paid_cache _).mono (fun i => (timing _).trans (f i)))

theorem pay_head (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i => ((folio (m i) (j i) (l i) (o i)).heads,
                 (folio (m i) (j i) (l i) (o i)).fees)) U := by
  have p := (pay_cache g f l).seq
    (Fast.paid_headers _ (fun i => (covers (f i)).1) (fun i => (covers (f i)).2))
  apply p.congr
  intro i
  have a := Shell.good ((g i).good (l i))
  exact Prod.ext (a.heads_eq.trans (Shell.heads _)) (a.fees_eq.trans (Shell.fees _))

theorem pay_pile (l : I → Mem ℕ) (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i) :
    Paced F (fun i => ((m i,j i),l i,o i))
      (fun i k => thinPile ((folio (m i) (j i) (l i) (o i)).towers k)) U Q := by
  let z := fun i => station (m i) (j i) (l i) (o i)
  have p := Fast.Frozen.thin_towers z (fun i => Shell.good ((g i).good (l i)))
  exact (((pay_cache g f l).paced Q).seq
    ((p.cap v).mono (fun i => (timing _).trans (f i)))).congr (fun _ => Shell.towers _)


end NR15.Snow
