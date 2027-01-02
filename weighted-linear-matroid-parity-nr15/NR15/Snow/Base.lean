import NR15.Snow.Initial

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

open NR53.Repair NR53.Wedge
variable {z z' : Cabinet F} {g : Fin n → Fin n} {K : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {G : Grid F} {labels : Mem ℕ}


variable {p r : ℕ} {S : Selection r} {τ : Reprice.Task (Ordinary.Name p S) n} {v Y : Grid F}

theorem base (r : Levelled τ g (deck (folio n d labels out) 0 Y) v K M)
    (a : Handoff.Table d n K G) :
    Frost.Snapshot (deck (folio n d labels out) 0 Y) (drawer n d labels out G) := by
  have w : (Repair.printed (deck (folio n d labels out) 0 Y)).1.1 = n := rfl
  refine shadow w (roots_of_level r) rfl a rfl ?_
  intro i h
  change ((folio n d labels out).towers i).2.1 = 0
  rw [Refill.File.towers,tab_out _ _ (show (folio n d labels out).width ≤ i from h)]
  rfl

def loaded (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) (table : Grid F × Grid F)
    (rows : Grid F) : Chain.Desk F := (drawer n d labels out table.1,table,rows)

theorem pay_loaded (g : ∀ i, FormReady (m i) (j i) (o i))
    (f : ∀ i, tax (m i) (j i) (o i) ≤ U i)
    (l : I → Mem ℕ) (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i)
    (T : I → Grid F × Grid F) (Z : I → Grid F) :
    Paced F (fun i => (((m i,j i),l i,o i),T i,Z i))
      (fun i => loaded (m i) (j i) (l i) (o i) (T i) (Z i)) U Q := by
  have e := Paced.input (F:=F) (a:=fun i => (((m i,j i),l i,o i),T i,Z i)) (T:=U) (Q:=Q)
  exact ((e.fst.pair e.snd.fst.fst).seq (pay_drawer g f l v (fun i => (T i).1))).pair e.snd


end NR15.Snow
