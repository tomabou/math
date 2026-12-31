import NR53.PackCard
import NR53.PackSlotCost

/-! Pay for the mutable output header and the full set of scalar reads, equality tests and owner queries in a pricing deck. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
open Recovery
theorem fixed_spare : Fixed F (fun _ : X => spare) :=
  ((Fixed.bit false).pair ((Fixed.bit false).pair (.bit false))).pair
    ((Fixed.num 0).pair ((Fixed.int 0).pair ((Fixed.bit false).pair (.num 0))))

theorem fixed_card {v : X → Mem ℤ} {j : X → ℕ}
    (x : Fixed F p) (y : Fixed F v) (a : Fixed F i) (b : Fixed F j)
    (c : X → Mem ℕ) (w : ∀ z, c z (i z) = j z) :
    Fixed F (fun z => (p z).card (v z) (c z) (i z)) := by
  have t := x.fst.snd.get a
  have l := t.snd.fst.both (fixed_at x a).neg
  have r := (Fixed.bit false).pair (t.snd.snd.pair l)
  have e := ((y.get t.fst).plus (y.get a)).sameInt (.int 0)
  have f := (x.fst.snd.get t.fst).snd.snd.xor t.snd.snd
  exact (r.pair (t.fst.pair ((y.get a).pair ((e.both f).pair b)))).congr (fun z => by
    simp only [Board.card,w];rfl)

theorem pay_deck (q : I → X) {v : X → Mem ℤ} {j : X × ℕ → ℕ}
    (x : Fixed F p) (y : Fixed F v) (f : Fixed F j)
    (h : Budget T) (e : ∀ i, ((p (q i)).n:ℝ) ≤ T i) :
    Paid F q (fun i => (p (q i)).deck (v (q i)) (fun k => j (q i,k))) T := by
  have t := Fixed.var (F:=F) (X:=X × ℕ)
  have a := fixed_card (t.fst.seq x) (t.fst.seq y) t.snd f
    (fun z i => j (z.1,i)) (fun _ => rfl)
  have n := x.fst.fst.fst
  exact (n.paid q h).pair (n.payTab fixed_spare a q h e)
end NR53.Packing
