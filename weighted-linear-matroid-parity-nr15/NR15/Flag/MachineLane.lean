import NR15.Flag.MachineBack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace DeskPay
open Parameters
open Ordered.Pale
variable {I : Type} {T : I → ℝ} {P : I → Size} {D E : I → Market.Desk F}
    {G H : I → Grid F} {L : I → Labels}
    (g : ∀ i, Fund c (P i) (T i))
    (v : ∀ i, Point c (P i) (D i) (G i))
variable {A : ∀ i, Change (D i) (E i)} {U : ∀ i, Archive ok pos c (P i) (D i)}
    (Y : ∀ i, Prune (U i) (A i) (H i)) (fee : ∀ i, (U i).cost (A i) ≤ T i)
include g Y fee

theorem lanes :
    Paid F (fun i => survey (A i) (U i)) (fun i => (Y i).lane) T := by
  let v := fun i => (U i).x.v
  let x := fun i => (U i).x
  let a := fun i => (x i).scene ok pos
  let h := fun i => (Ridge.erase (world (D i)) (world (E i)) (A i).log).2
  let p := fun i => Dock.shipment (a i) (h i) (Y i).Y.1
  let w := fun i => survey (A i) (U i)
  have b := budget g
  have r := (Fixed.var (F:=F)).paid w b
  have l := r.fst.seq (pay_plate g v)
  have y := ((r.fst.seq (pay_index g v)).pair (marks g Y).fst.snd).pair (r.fst.seq (paid_size g v))
  have m : Paid F w (fun i => (p i).1.2) T := by
    refine y.seq (Dock.paid_marks b ?_)
    intro i
    refine (Nat.cast_le.mpr ?_).trans (g i).simple
    change (D i).n * (Ridge.extentCount (world (D i))+1) ≤ _
    have f : Ridge.extentCount (world (D i))+1 ≤ 8*rank (P i) := by
      have := (v i).positive
      have := (v i).slots
      omega
    refine (Nat.mul_le_mul (v i).dims f).trans ?_
    linarith only [Nat.zero_le (total (P i)*rank (P i))]
  have j : Paid F w p T := (l.fst.pair m).pair
    ((pay_cargo g Y fee).fst.pair (((Fixed.num 0).paid w b).pair l.snd))
  have t := fun i => listed g x ok pos (fun i => (Y i).keys) i
  have k := j.seq (Dock.paid_manifest b
    (fun i c => (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (t i c))
    (fun i c => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (t i c)))
  refine k.seq (Dock.paid_order b ?_)
  intro i u
  have z := Dock.cost (Y i).keys (h i) u
  cases u
  · exact (Nat.cast_le.mpr z).trans ((Nat.cast_le.mpr (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans (g i).width)
  exact (Nat.cast_le.mpr z).trans (g i).height

omit fee in
theorem limits (i : I) : Dock.bounded
    (Dock.job ((U i).x.scene ok pos) (Y i).lane (Y i).Y.2) (T i) := by
  obtain ⟨w,h⟩ := (Y i).sizes
  let a := (g i).funds (U i).x.v
  have p : (D i).n ≤ 2*Parameters.spread c (P i)*total (P i) :=
    (U i).x.v.dims.trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide) (Parameters.pos ..)))
  have r : dark (D i) ≤ Parameters.spread c (P i)*rank (P i) :=
    (U i).x.v.width.trans (Nat.le_mul_of_pos_left _ (Parameters.pos ..))
  exact ⟨(Nat.cast_le.mpr w).trans (g i).width,a.width,
    (Nat.cast_le.mpr h).trans (g i).height,a.count,
    (g i).table_cost h p,(g i).table_cost r w,(g i).table_cost h w⟩

theorem printed :
    Paid F (fun i => survey (A i) (U i)) (fun i => (Y i).table) T := by
  let w := fun i => survey (A i) (U i)
  have b := budget g
  have q := (Fixed.var (F:=F)).paid w b
  have v := fun i => (U i).x.v
  have r := (paid_world g v).thenFixed
    (show Fixed F (fun x : Cabinet F => Level.count x) by circuit) b
  have z := q.fst.seq ((paid_size g v).pair (r.pair (pay_codes g v)))
  exact (((lanes g Y fee).pair z).pair (pay_cargo g Y fee).snd).seq
    (Dock.paid_print b (limits g Y))

end DeskPay
end NR15.Flag.Aux.Epoch
