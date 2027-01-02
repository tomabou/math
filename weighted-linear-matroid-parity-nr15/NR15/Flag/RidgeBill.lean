import NR15.Flag.RidgeIndex
import NR15.Flag.RidgePay
/-! All chain indices in the budget of a directory traversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ} (p₀ : ∀ i, Level.Sound (t i) (u i))

def first (x : Cabinet F) := (book x,levelsAt (book x))
def second (x : Cabinet F) := (first x,size (book x) (first x).2)
include p₀

theorem pay_size :
    Paid F (fun i => first (u i)) (fun i => (second (u i)).2) (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  apply pay_slots (z:=fun i => first (u i))
    (f:=fun i q => (NR53.enumerate (below (book (u i)) (first (u i)).2 q)
      (slots u i)).1) p₀ (.num 0) (Fixed.var.fst.snd.fst.paid _ b)
  have e : Fixed F (fun z : ((Book F × Mem ℕ) × ℕ) × ℕ =>
      below z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.fst.snd.fst e
    (fun j : Tick (slots u) => (first (u j.1),j.2.val)) (fun _ => unit_budget _)
    (fun j => unit_slots (p₀ j.1))).fst

theorem pay_heads :
    Paid F (fun i => first (u i)) (fun i => (index (u i)).2.2.1) (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  apply pay_slots (z:=fun i => first (u i))
    (f:=fun i q => decide ((NR53.enumerate (senior (book (u i)) (first (u i)).2 q)
      (slots u i)).1 = 0)) p₀ (show Fixed F (fun _ => false) by circuit)
      (Fixed.var.fst.snd.fst.paid _ b)
  have e : Fixed F (fun z : ((Book F × Mem ℕ) × ℕ) × ℕ =>
      senior z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit
  have v : Budget (fun j : Tick (slots u) => unit (u j.1)) := fun _ => unit_budget _
  exact (Fixed.enumerate Fixed.var.fst.fst.snd.fst e
    (fun j : Tick (slots u) => (first (u j.1),j.2.val)) v
    (fun j => unit_slots (p₀ j.1))).fst.thenFixed
      (show Fixed F (fun n : ℕ => decide (n = 0)) by circuit) v

theorem pay_list :
    Paid F (fun i => second (u i)) (fun i => (index (u i)).2.2.2) (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  apply pay_slots (z:=fun i => second (u i))
    (f:=fun i q => path (book (u i)) (first (u i)).2 (second (u i)).2 q (slots u i)) p₀
    ((Fixed.num 0).empty) (Fixed.var.fst.fst.snd.fst.paid _ b)
  have e : Fixed F (fun z : ((((Book F × Mem ℕ) × Mem ℕ) × ℕ) × ℕ) × Mem ℕ =>
      slotStep z.1.1.1.1.1 z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by circuit
  exact Fixed.payScan Fixed.var.fst.fst.fst.snd.fst ((Fixed.num 0).empty) e
    (fun j : Tick (slots u) => (second (u j.1),j.2.val)) (fun _ => unit_budget _)
    (fun j => unit_slots (p₀ j.1))

theorem pay_index :
    Paid F (fun i => Uncut.thin (u i)) (fun i => index (u i)) (fun i => Level.rate (u i)) := by
  apply (pay_book p₀).seq
  have a := Paid.input.pair (pay_levelsAt p₀)
  have m := a.seq (pay_size p₀)
  exact a.pair (m.pair ((a.seq (pay_heads p₀)).pair ((a.pair m).seq (pay_list p₀))))

end NR15.Flag.Aux.Ridge

