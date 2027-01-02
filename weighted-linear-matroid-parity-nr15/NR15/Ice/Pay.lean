import NR15.Ice.Incoming
import NR15.Tier.AwRun
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ice

open NR15.Transmit

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Phys NR53.Phys.Reader NR53.Front
open Matrix Finset NR15.Log NR15.Ruler NR53.Phys.Uncut
open NR53.Branched NR53.Branched.Rescan.Renew NR53.Branched.Rescan.Renew.Raise
open NR53.Phys.Uncut.Timeline.Track NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {δ : ℝ}
  {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F} {solver : Sparse.Input F → Sparse.Stage F}
  {m : Mem Bool} {C N W j k R : ℕ} {s : Batch F}
  {z : Cabinet F} {x : Tableau F} {V : Grid F}
  {u₀ : ι → Grid F × Grid F} {v₀ : ι → Grid F}
  {k₀ w₀ n₀ j₀ c₀ r₀ : ι → ℕ} {m₀ : ι → Mem Bool}
  {z₀ z₁ : ι → Cabinet F} {x₀ : ι → Tableau F}


variable (nn : ∀ D j, 0 ≤ fees D j)
  (iss : Issuer F) (hg : HotSolves solver) (q : Review.ComponentPaced solver domain fees)
  (o : ∀ i, domain (a i).run)
  (ok : ∀ i, Pass solver (a i) (m₀ i) (z₀ i) (x₀ i) (n₀ i) (c₀ i) (w₀ i) (j₀ i) (k₀ i))

variable (e : ∀ i, Match (z₀ i) (z₁ i))
include nn iss hg q o ok e
set_option maxHeartbeats 2300000 in
theorem paid_room (h : 0 < δ) (u₀ : ι → Grid F × Grid F) (v₀ : ι → Grid F)
    (r : ∀ i, Room δ fees (a i) (n₀ i) (c₀ i) (w₀ i) (j₀ i) (k₀ i) (r₀ i) (T i)) :
    Paced F (fun i => (((a i,m₀ i),c₀ i,z₁ i,x₀ i),u₀ i,r₀ i,v₀ i))
      (fun i => whole solver (a i) (m₀ i) (c₀ i) (z₀ i) (x₀ i) (u₀ i) (r₀ i) (v₀ i))
      T (fun i => (a i).delay) := by
  let y := fun i => (((a i,m₀ i),c₀ i,z₁ i,x₀ i),u₀ i,r₀ i,v₀ i)
  let src := fun i => incoming (a i).width (z₀ i) (x₀ i)
  have w : Budget T := fun i => ((a i).hot_min nn).1.trans (r i).hot
  have g := fun i => (ok i).allowed
  have B := Paced.input (F:=F) (a:=y) (T:=T) (Q:=fun i => (a i).delay)
  have S := B.fst.fst.fst
  have p := S.seq ((hot_paced nn iss hg q o g).mono fun i => (r i).hot)
  have m := (S.pair B.snd.fst).seq (move_paced (j₀:=u₀) (b₀:=w₀) (k₀:=fun i => 148*k₀ i)
    nn iss hg q o g (fun i => (ok i).sizes) (fun i => (r i).hot) (fun i => (r i).steps))
  have i₀ := B.fst.snd.snd.thenPaid ((incoming_run e (fun i => (ok i).read)).mono
    fun i => (r i).input)
  have t := ((S.pair i₀).pair B.snd.snd).seq
    (send_paced (src:=src) (R₀:=r₀) (X₀:=v₀) nn iss hg q o g (fun _ => rfl)
      (fun i => (ok i).probes) (fun i => (r i).hot) (fun i => (r i).legs))
  have f := B.fst.snd.fst.thenPaid ((Paid.input (F:=F) (a:=c₀) (T:=T)).thenFixed
    (show Fixed F (fun _ : ℕ => false) by circuit) w)
  have l := ((S.fst.fst.pair B.fst.snd.fst).pair (p.snd.pair B.fst.fst.snd)).pair (f.pair m)
  exact p.pair ((l.thenPaid ((Hull.paid h (fun i => (ok i).permit) (fun _ => false)
    (fun i => move solver (a i) (u₀ i))).mono fun i => (r i).flags)).pair t)

theorem whole_paced (h : 0 < δ) (u₀ : ι → Grid F × Grid F) (r₀ : ι → ℕ) (v₀ : ι → Grid F) :
    Paced F (fun i => (((a i,m₀ i),c₀ i,z₁ i,x₀ i),u₀ i,r₀ i,v₀ i))
      (fun i => whole solver (a i) (m₀ i) (c₀ i) (z₀ i) (x₀ i) (u₀ i) (r₀ i) (v₀ i))
      (fun i => duration δ fees (a i) (n₀ i) (c₀ i) (w₀ i) (j₀ i) (k₀ i) (r₀ i))
      (fun i => (a i).delay) :=
  paid_room nn iss hg q o ok e h u₀ v₀ fun i => (ok i).room nn h.le (r₀ i)



end NR15.Ice
