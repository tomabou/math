import NR53.BookRunAddress

/-! Costed queries for a card and a pointer, with explicit bounds tests even outside the table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

abbrev CellQuery (F : Type) := Inspect F × ℕ

def tariff (q : Cache F) := logFactor q.1.1.2.1.1 + logFactor q.1.1.1.count
theorem tariff_eq (q : Cache F) : (tariff q:ℝ) = rate q := Nat.cast_add _ _
theorem tariff_pos (q : Cache F) : 1 ≤ tariff q :=
  (logFactor_pos _).trans (Nat.le_add_right _ _)

def request (y : CellQuery F) : Inspect F := (y.1.1,y.1.2.1,y.2)
theorem fix_request : Fixed F (request (F:=F)) := by
  have q := Fixed.var (F:=F) (X:=CellQuery F)
  exact q.fst.fst.pair (q.fst.snd.fst.pair q.snd)

theorem pay_card (a : ι → CellQuery F) :
    Paid F a (fun i => cardAt (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2)
      (fun i => Fast.price (a i).1.1.1.fast) := by
  have b : Budget (fun i => Fast.price (a i).1.1.1.fast) := fun _ => price_pos _
  have w := fix_request.paid a b
  have r := w.seq ((pay_parent _).pair (pay_view _).fst.snd)
  have v := Fixed.var (F:=F) (X:=CellQuery F × (ℕ × ℤ))
  have z := v.fst.fst.fst.fst.fst.fst.fst.fst.fst
  have i := v.fst.snd
  have k := fix_center z v.fst.fst.snd.fst i
  have g := (k.eq v.fst.fst.snd.snd).pair ((i.lt z.fst.fst.fst).pair (.bit false))
  have f := (Fixed.bit (F:=F) (X:=CellQuery F × (ℕ × ℤ)) false)
  have t := (Fixed.num (F:=F) (X:=CellQuery F × (ℕ × ℤ)) 0)
  have d := f.pair t
  have m := (f.pair (f.pair f)).pair (t.pair ((Fixed.int 0).pair d))
  exact (Paid.input.pair r).thenFixed
    ((i.lt (fix_size z)).by_test (g.pair (v.snd.fst.pair (v.snd.snd.pair d))) m) b

theorem pay_link (a : ι → CellQuery F) :
    Paid F a (fun i => linkAt (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2)
      (fun i => Fast.price (a i).1.1.1.fast) := by
  have b : Budget (fun i => Fast.price (a i).1.1.1.fast) := fun _ => price_pos _
  have l := (fix_request.paid a b).seq (pay_latest _).fst.snd
  have u := Paid.input (F:=F) (a:=a) (T:=fun i => Fast.price (a i).1.1.1.fast)
  have r := u.fst.seq ((pay_stay _).pair (pay_latest _).fst.fst)
  have v := Fixed.var (F:=F) (X:=CellQuery F × (Bool × Pointer) × Pointer)
  have z := v.fst.fst.fst.fst.fst.fst.fst.fst.fst
  have i := v.fst.snd
  have w := (v.snd.fst.fst.both (i.eq v.fst.fst.snd.snd)).branch v.snd.fst.snd v.snd.snd
  exact (u.pair (r.pair l)).thenFixed ((i.lt (fix_size z)).by_test w
    ((Fixed.bit false).pair ((Fixed.num 0).pair (Fixed.num 0)))) b

end NR53.Branched.Restitch.Slim
