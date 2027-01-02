import NR15.Flag.QuayMount

/-! No entries of the stored matrices are exposed by these
bookkeeping operations. The input contains the skin only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run
open NR15.Tier.Wire.Reader (cabinet)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  (d : Market.Desk F) (gate : ℕ)
  {M : Fold.Panel F}


def basic : Market.Request F := (d.t.array,Digit.bare d.x)
def card := (d.n,(bossAt d,singleAt d),(Study.tags d.t d.x).1)
abbrev CardData := ℕ × (Mem ℕ × Mem Bool) × Mem ℕ

structure Room (t : ℝ) : Prop where
  budget : 1 ≤ t
  rows : (d.t.rows:ℝ) ≤ t
  width : (d.n:ℝ) ≤ t
  count : (dark d:ℝ) ≤ t
  pairs : (↑(2*d.t.pairs:ℕ):ℝ) ≤ t

variable {a : ι → Market.Desk F}
    (b : Budget T) (g : ∀ i, Room (a i) (T i))

theorem paid_n (b : Budget T) :
    Paid F (fun i => basic (a i)) (fun i => (a i).n) T :=
  ((show Fixed F (fun x : Market.Request F => x.2.1.2.2.1.1.1.1.1.1) by circuit).paid
    (fun i => basic (a i)) b).congr fun i => (a i).q.filed.length

theorem paid_start (b : Budget T) :
    Paid F (fun i => basic (a i)) (fun i => Uncut.thin (world (a i))) T :=
  (((show Fixed F (fun x : Market.Request F => (x.2.1.2.2.1,0)) by circuit).seq
    Branched.fixed_start).paid _ b).congr fun _ => rfl

include b g
theorem paid_solo :
    Paid F (fun i => basic (a i)) (fun i => singleAt (a i)) T :=
  Market.pay_plant (.bit false)
    (show Fixed F (fun x : Market.Request F => x.1.rows) by circuit)
    (show Fixed F (fun z : Market.Request F × ℕ => z.1.2.1.1.2 z.2) by circuit)
    (show Fixed F (fun z : Market.Request F × ℕ => z.1.2.1.2.2.1.1.2 z.2) by circuit)
    (.bit true) _ b (fun i => (g i).rows)

theorem paid_tags :
    Paid F (fun i => basic (a i)) (fun i => Study.tags (a i).t (a i).x) T := by
  have n : Fixed F (fun x : Market.Request F => 2*x.1.pairs) := by circuit
  have v : ∀ i, (↑(2*(basic (a i)).1.pairs:ℕ):ℝ) ≤ T i := fun i => (g i).pairs
  have j : Fixed F (fun z : Market.Request F × ℕ =>
      Study.index z.1.2.1.2.2.2.2 z.2) := by circuit
  have p : Fixed F (fun z : Market.Request F × ℕ =>
      Terminal.name z.1.2.1.2.2.2.2 (z.2/2) (decide (z.2%2=0))) := by circuit
  have d : Fixed F (fun z : Market.Request F × ℕ => z.2/2) := by circuit
  exact (Market.pay_plant (.num 0) n (.bit true) j p _ b v).pair
    (Market.pay_plant (.num 0) n (.bit true) j d _ b v)

theorem paid_card :
    Paid F (fun i => basic (a i)) (fun i => card (a i)) T :=
  (paid_n b).pair ((((show Fixed F (fun z : Market.Request F =>
    z.2.1.2.2.1.1.1.1.2.1) by circuit).paid _ b).pair (paid_solo b g)).pair (paid_tags b g).fst)

end NR15.Flag.Ordered.Bottom.Pass.Harbor
