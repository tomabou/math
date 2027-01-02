import NR15.Flag.PaleCounter

/-! Rank-indexed reads from a common dark-only replay. The two
scalars are the trial values of the new pair itself. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Counter
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


abbrev Lines (F : Type) := Mem F × (F × Mem F) × F × Mem F
abbrev Client (F : Type) := Window × Lines F

def route (x : Window) (M : Mem F) :=
  Stack.spread x.1.1 (fun _ => 0) (fun j => M (addr x.2 j))
def material (x : Client F) : Contacts F :=
  (x.1.1,(0,route x.1 x.2.1),(x.2.2.1.1,route x.1 x.2.2.1.2),
    x.2.2.2.1,route x.1 x.2.2.2.2)
def emit (x : Client F) := Contacts.records (material x)

theorem on_list {x : Handle} {M : Mem F} (t : i ∈ slots x) :
    route (ready x) M i = M (addr x i) := Stack.spread_on (present t)

theorem paid_ready {a : ι → Handle} (u : Budget T) (w : ∀ i, (width (a i):ℝ) ≤ T i) :
    Paid F a (ready ∘ a) T := by
  have p := (show Fixed F width by circuit)
  have r : Paid F a (ids ∘ a) T := (p.paid a u).pair (p.payTab (Fixed.num 0) Fixed.var.snd a u w)
  have k := (Paid.input.pair r).seq (Stack.paid_take _ Fixed.var.snd
    (show Fixed F (fun x : (Handle × Ids) × ℕ => marked x.1.1 x.2) by circuit) u w)
  exact (k.pair r.snd).pair Paid.input

variable {a : ι → Client F} (u : Budget T) (w : ∀ i, ((a i).1.1.1.1:ℝ) ≤ T i)

include u w
theorem paid_route {f : Client F → Mem F} (g : Fixed F f) :
    Paid F a (fun i => route (a i).1 (f (a i))) T :=
  Stack.pay_spread ((Fixed.var.fst.seq g).get
    (show Fixed F (fun x : Client F × ℕ => addr x.1.1.2 x.2) by circuit))
    Fixed.var.fst.fst.fst (Fixed.lit 0).empty u w

theorem paid_material : Paid F a (material ∘ a) T := by
  have p := Fixed.var (X:=Client F) (F:=F)
  exact (p.fst.fst.paid a u).pair ((((Fixed.num 0).paid a u).pair
    (paid_route u w p.snd.fst)).pair
    (((p.snd.snd.fst.fst.paid a u).pair (paid_route u w p.snd.snd.fst.snd)).pair
      ((p.snd.snd.snd.fst.paid a u).pair (paid_route u w p.snd.snd.snd.snd))))

theorem paid_emit : Paid F a (emit ∘ a) T :=
  (paid_material u w).seq (Contacts.paid _ u w)

end NR15.Flag.Ordered.Pale.Counter

