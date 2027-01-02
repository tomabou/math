import NR15.Tier.VfInput
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Sight
variable (a : Sight F) (α : Passes F σ) (β : SignedTerminal.Solver α)


theorem pay_record : Paid F (request (F:=F)) record (pay α β) := by
  have b := budget α β
  have k : Paid F (source (F:=F)) (fun a => (a.n,Digit.height a.d.x)) (pay α β) :=
    ((show Fixed F (fun x : Request F => (x.2.1.2.2.1.1.1.1.1.1,x.2.1.2.2.1.1.1.1.1.2)) by circuit).paid _ b).congr
      (fun a => Prod.ext a.d.physical rfl)
  have w := pay_book α β
  have p : Paid F (source (F:=F)) (fun a => a.d.t.pairs) (pay α β) :=
    (show Fixed F (fun x : Request F => x.1.pairs) by circuit).paid _ b
  have c := (p.pair w).seq (pay_census α β)
  have z := Paid.input (F:=F) (a:=request (F:=F)) (T:=pay α β)
  have g := k.pair (w.pair (c.pair (((p.pair w).pair c).seq (pay_reverse α β))))
  have v := (Mini.pay_page (n (F:=F)) (fun a => a.X) (fun a => a.d.sound) win).mono
    (U:=pay α β) (fun d => (Wire.Reader.lookup_le _).trans (d.first_cost α β))
  have e := (z.fst.fst.seq (pay_start α β)).pair z.fst.snd
  exact (z.fst.fst.seq g).pair (z.snd.pair (e.seq v))


abbrev Point (F : Type) [Field F] [DecidableEq F] := Tick (Sight.n (F:=F))
def busy (j : Point F) := j.1.accepted j.2.val
abbrev Item (F : Type) [Field F] [DecidableEq F] := {j : Point F // busy j = true}
def index (j : Item F) : j.val.1.J :=
  ((j.val.1.accepts _ j.val.2.isLt).mp j.property).choose
theorem key_index (j : Item F) : key (index j) = j.val.2.val :=
  ((j.val.1.accepts _ j.val.2.isLt).mp j.property).choose_spec.1
theorem small_index (j : Item F) : j.val.1.Small (index j) :=
  ((j.val.1.accepts _ j.val.2.isLt).mp j.property).choose_spec.2

abbrev cost (j : Point F) := j.1.allot α β j.2.val
abbrev wait (j : Point F) := j.1.lag α

variable {X Y : Type} (a : Sight F → X) (v : Y) (f : Sight F → ℕ → Y)
def atPoint (j : Point F) := (a j.1,j.2.val)


theorem visit (base : Fixed F (fun _ : X => v))
    (num : Paid F a (Sight.n (F:=F)) (pay α β))
    (step : Paced F (atPoint a) (fun j => f j.1 j.2.val) (cost α β) (wait α)) :
    Paced F a (fun d => tab v d.n (f d)) (pay α β) (fun d => d.lag α) := by
  let g := fun (d : Sight F) (k : ℕ) => tab v k (f d)
  let z := fun j : Point F => (atPoint a j,g j.1 j.2.val)
  have t := budget α β
  have b : Budget (cost α β) := fun j => j.1.allot_one α β _
  have u := Paced.input (F:=F) (a:=z) (T:=cost α β) (Q:=wait α)
  have start : Paid F a (fun d => g d 0) (pay α β) := by
    apply (base.empty.paid _ t).congr
    intro d
    funext i
    exact (tab_out v _ (Nat.zero_le _)).symm
  refine Paced.amortized (s:=g) (U:=fun d j => d.allot α β j)
    t (fun d j _ => d.allot_one α β j) 1
    (fun d => by simpa using d.allot_sum α β) (num.paced _) (start.paced _) ?_
  have p := ((u.pair (u.fst.seq step)).thenFixed
    (show Fixed F (fun x : ((X × ℕ) × Mem Y) × Y => store x.1.2 x.1.1.2 x.2) by circuit) b)
  exact p.congr fun j => tab_succ _ _ _

theorem visit_if (base : Fixed F (fun _ : X => v))
    (num : Paid F a (Sight.n (F:=F)) (pay α β))
    (test : Paid F (atPoint a) busy (cost α β))
    (step : Paced F (fun j : Item F => atPoint a j)
      (fun j => f j.val.1 j.val.2.val) (fun j => cost α β j) (fun j => wait α j))
    (idle : ∀ j : Point F, busy j = false → f j.1 j.2.val = v) :
    Paced F a (fun d => tab v d.n (f d)) (pay α β) (fun d => d.lag α) := by
  have b : Budget (cost α β) := fun j => j.1.allot_one α β _
  refine visit α β a v f base num ?_
  have no : Paced F (fun j : {j : Point F // busy j = false} => atPoint a j)
      (fun _ => v) (fun j => cost α β j) (fun j => wait α j) :=
    (((Fixed.left.seq base).paid (atPoint a) b).paced (wait α)).pull Subtype.val
  have next := Paced.choose (b:=fun j => f j.1 j.2.val) (d:=fun _ => v)
    b (test.paced _) step no
  refine next.congr ?_
  intro j
  split
  · rfl
  next e => exact (idle j (Bool.eq_false_iff.mpr e)).symm


end Sight
end NR15.Tier.Market
