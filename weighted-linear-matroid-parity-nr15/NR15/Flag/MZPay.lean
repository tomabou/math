import NR15.Flag.MZEncode
import NR53.Amortized
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate

open NR53 NR15.Run Finset NR53.Postorder NR53.Wedge.Spin.Deferred.Ledger
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}
  {T : ι → ℝ} {k l i n m t o : ℕ}
local notation "pt" => NR53.Postorder.Split.cut

namespace Bundle
abbrev Stage (F : Type) := (Bundle F × ℕ) × Record F
theorem pay_step (a : ι → Stage F) :
    Paid F a
      (fun i => (a i).1.1.write (a i).1.2 (a i).2
        ((a i).1.1.flags (a i).2 (a i).1.2) ((a i).1.1.column (a i).1.2))
      (fun i => (a i).1.1.cost (a i).1.2) := by
  let U := fun i => (a i).1.1.cost (a i).1.2
  have b : Budget U := fun _ => positive _ _
  have j := Bag.pay_apply (F:=F) (X:=Bool) (b:=fun x : Stage F => x.1.1.joins x.1.2)
    (old:=fun x => x.1.1.enter x.2 x.1.2) (v:=fun _ => true) a b
    (fun i => by unfold U cost; linarith [Nat.cast_nonneg (α:=ℝ) (((a i).1.1.edits (a i).1.2).1)])
    (by circuit) (by circuit) (by circuit)
  have m := Bag.pay_apply (F:=F) (X:=F) (b:=fun x : Stage F => x.1.1.edits x.1.2)
    (old:=fun _ _ => 0) (v:=fun x => x.1.1.1.ticket.tape.2.2 x.1.1.2 (x.1.1.1.ticket.next x.2))
    a b (fun i => by unfold U cost; linarith [Nat.cast_nonneg (α:=ℝ) (((a i).1.1.joins (a i).1.2).1)])
    (by circuit) (by circuit) (by circuit)
  have r := Paid.input (F:=F) (a:=a) (T:=U)
  exact (r.pair (j.pair m)).thenFixed
    (show Fixed F (fun x : Stage F × Mem Bool × Mem F =>
      let s := x.1.1.1
      let k := x.1.1.2
      let i := (s.ticket.tape.2.1.2 k).1
      s.write k x.1.2 x.2.1 (store x.2.2 (s.ticket.prev i) (s.ticket.tape.2.2 k i))) by circuit) b
end Bundle

namespace Seed
structure Meter (z : Seed F) (c : ℝ) : Prop where
  min : 1 ≤ c
  grid : Pack.Board.gridTime z.board z.bands ≤ c
  num : (z.bands.1:ℝ) ≤ c
  quota : 2*(z.widths:ℝ)+z.depth ≤ c

variable (a : ι → Seed F) (q : ∀ i, Meter (a i) (T i))
include q

theorem pay_rewrite :
    Paid F a (fun i => (a i).rewrite) T :=
  Fixed.payTab (show Fixed F (fun x : Seed F => x.widths) by circuit)
    (.num 0) (show Fixed F (fun x : Seed F × ℕ => x.1.addr (x.1.source x.2)) by circuit)
    a (fun i => (q i).min)
    (fun i => by linarith only [(q i).quota,Nat.cast_nonneg (α:=ℝ) (a i).widths,
      Nat.cast_nonneg (α:=ℝ) (a i).depth])

theorem pay_bundle :
    Paid F a (fun i => (a i).bundle) T := by
  have b : Budget T := fun i => (q i).min
  have r (i : ι) : ((a i).widths:ℝ) ≤ T i := by
    linarith only [(q i).quota,Nat.cast_nonneg (α:=ℝ) (a i).widths,Nat.cast_nonneg (α:=ℝ) (a i).depth]
  have g := (show Fixed F (fun x : Seed F => (x.board,x.bands)) by circuit).paid a b
  have v := g.seq ((Pack.Board.paid_grid _).mono fun i => (q i).grid)
  have k := Paid.input (F:=F) (a:=a) (T:=T)
  have j := (k.pair v).seq (Bag.pay_gather (F:=F)
    (key:=fun x : (Seed F × Grid ℕ) × ℕ => x.1.1.key x.1.2 x.2)
    (val:=fun x => x.2 % x.1.1.width) (len:=fun x => x.1.widths)
    _ b r (by simp only [key,ite_and];circuit) (by circuit) (by circuit))
  have z := Bag.pay_gather (F:=F) (key:=fun x : Seed F × ℕ => x.1.position x.2)
    (val:=fun x => x.2 % x.1.width) (len:=Seed.widths)
    a b r (by simp only [position,ite_and];circuit) (by circuit) (by circuit)
  have c := Bag.pay_gather (F:=F) (key:=fun x : Seed F × ℕ => pt x.1.bands x.2)
    (val:=fun x => x.2) (len:=fun x => x.bands.1)
    a b (fun i => (q i).num) (by circuit) (by circuit) (by circuit)
  exact k.pair (j.pair (z.pair c))

theorem pay_record :
    Paid F (fun i => (a i).bundle)
      (fun i => (a i).bundle.record (a i).depth) T := by
  have b : Budget T := fun i => (q i).min
  refine Paid.amortized (s:=fun i => (a i).bundle.record)
    (n:=fun i => (a i).depth) (U:=fun i => (a i).bundle.cost)
    b (fun _ j _ => Bundle.positive _ _) 1 ?_ ?_ ?_ ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact (a i).total.trans (q i).quota
  · exact (show Fixed F (fun x : Bundle F => x.ticket.depth) by circuit).paid _ b
  · exact (show Fixed F (fun _ : Bundle F => Bundle.plain F) by circuit).paid _ b
  · exact Bundle.pay_step _

theorem pay_transform :
    Paid F a (fun i => (a i).transform) T := by
  have y := (pay_bundle a q).seq (pay_record a q)
  exact (Paid.input.pair y).thenFixed
    (show Fixed F (fun x : Seed F × Record F => (x.1.depth,(x.1.width,x.2.1),x.2.2)) by circuit)
    (fun i => (q i).min)

end Seed
end NR15.Flag.Macro.Migrate
