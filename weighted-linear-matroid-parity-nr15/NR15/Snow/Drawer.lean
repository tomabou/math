import NR15.Snow.Read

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


theorem pay_trunk (g : ∀ i, FormReady (m i) (j i) (o i))
    (f : ∀ i, tax (m i) (j i) (o i) ≤ U i)
    (l : I → Mem ℕ) (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i) :
    Paced F (fun i => ((m i,j i),l i,o i))
      (fun i => Uncut.thin (trunk (m i) (j i) (l i) (o i))) U Q := by
  let z := fun i => ((m i,j i),l i,o i)
  have t : Budget U := fun i => (covers (f i)).1
  have w := pay_head g f l
  have a := Paid.input (F:=F) (a:=z) (T:=U)
  have y := Fixed.lit (F:=F) (X:=Preparing F) 0
  have b := Fixed.num (F:=F) (X:=Preparing F) 0
  have h := (y.empty.empty.pair y.empty).paid z t
  have l₁ := (a.fst.pair (w.fst.pair h)).pair w.snd
  have r := (((Fixed.int 0).pair (b.pair b.empty)).pair (b.pair y.empty.empty)).paid z t
  exact (((l₁.pair r.fst).pair r.snd).paced Q).pair (pay_pile g f l v)

theorem pay_drawer (g : ∀ i, FormReady (m i) (j i) (o i))
    (f : ∀ i, tax (m i) (j i) (o i) ≤ U i)
    (l : I → Mem ℕ) (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i) (V : I → Grid F) :
    Paced F (fun i => (((m i,j i),l i,o i),V i))
      (fun i => drawer (m i) (j i) (l i) (o i) (V i)) U Q := by
  let z := fun i => (((m i,j i),l i,o i),V i)
  have t : Budget U := fun i => (covers (f i)).1
  have r := Paced.input (F:=F) (a:=z) (T:=U) (Q:=Q)
  have w := r.fst.seq (pay_trunk g f l v)
  have y := (r.fst.fst.fst.pair w).seq
    ((Journal.pay_levels _ t (fun i => (covers (f i)).2)).paced Q)
  exact (w.pair (y.pair r.snd)).seq ((Frost.fixed_embed.paid _ t).paced Q)


end NR15.Snow
