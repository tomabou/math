import NR15.Tier.FoldBudget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {X Y : Type} {u : I → Cabinet F} {t : I → ℕ} (p₀ : ∀ i, Level.Sound (t i) (u i))

def titled (x : Cabinet F) := (book x, levels (book x))
def placed (w : Book F) := (w,positions w.2 w.2.1)
def numbered (w : Book F) (l : Mem ℕ) :=
  (w.2.1,l,codes w.2 l)

include p₀

theorem pay_positions :
    Paid F (fun i => book (u i)) (fun i => placed (book (u i))) (fun i => Level.rate (u i)) := by
  refine Paid.input.pair ?_
  have e : Fixed F (fun z : (Book F × ℕ) × Grid ℕ => place z.1.1.2 z.1.2 z.2) := by circuit
  exact Fixed.payScan Fixed.var.snd.fst ((Fixed.num 0).empty.empty) e _
    (fun _ => Level.rate_ge _) (fun i => rate_slots (p₀ i))

theorem pay_next :
    Paid F (fun i => book (u i)) (fun i => next (book (u i))) (fun i => Level.rate (u i)) := by
  apply (pay_positions p₀).seq
  apply pay_slots (z:=fun i => placed (book (u i))) (base:=fun _ => 0)
    (f:=fun i q => tab 0 (Level.width (u i)) (pick (book (u i)) (placed (book (u i))).2 q))
    p₀ ((Fixed.num 0).empty) (Fixed.var.fst.snd.fst.paid _ (fun _ => Level.rate_ge _))
  have e : Fixed F (fun z : ((Book F × Grid ℕ) × ℕ) × ℕ =>
      pick z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit
  exact Fixed.payTab (Level.fixed_width Fixed.var.fst.fst.fst) (.num 0) e
    (fun j : Tick (slots u) => (placed (book (u j.1)),j.2.val))
    (fun _ => unit_budget _) (fun j => unit_width (u j.1))

theorem pay_numbered :
    Paid F (fun i => titled (u i)) (fun i => numbered (book (u i)) (levels (book (u i))))
      (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  have a := Fixed.var (F:=F) (X:=Book F × Mem ℕ)
  refine (a.fst.snd.fst.paid _ b).pair ((a.snd.paid _ b).pair ?_)
  apply pay_slots (z:=fun i => titled (u i))
    (f:=fun i q => (NR53.enumerate (earlier (Level.directory (u i)) (levels (book (u i))) q)
      (slots u i)).1) p₀ (.num 0) (a.fst.snd.fst.paid _ b)
  have e : Fixed F (fun z : ((Book F × Mem ℕ) × ℕ) × ℕ =>
      earlier z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.fst.snd.fst e
    (fun j : Tick (slots u) => (titled (u j.1),j.2.val)) (fun _ => unit_budget _)
    (fun j => unit_slots (p₀ j.1))).fst

theorem pay_sorted :
    Paid F (fun i => titled (u i))
      (fun i => sorted (Level.directory (u i)) (levels (book (u i))))
      (fun i => Level.rate (u i)) := by
  have e : Fixed F (fun z : ((ℕ × Mem ℕ × Mem ℕ) × ℕ) × Mem Ids =>
      arrange z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) := by circuit
  apply (pay_numbered p₀).seq
  exact Fixed.payScan Fixed.var.fst (((Fixed.num 0).pair (Fixed.num 0).empty).empty) e
    (fun i => numbered (book (u i)) (levels (book (u i))))
    (fun _ => Level.rate_ge _) (fun i => rate_slots (p₀ i))

theorem pay_spine :
    Paid F (fun i => titled (u i)) (fun i => spine (book (u i))) (fun i => Level.rate (u i)) := by
  apply pay_slots (z:=fun i => titled (u i)) (f:=fun i => strong (book (u i)) (levels (book (u i))))
    p₀ (.num 0) (Fixed.var.fst.snd.fst.paid _ (fun _ => Level.rate_ge _))
  have e : Fixed F (fun z : ((Book F × Mem ℕ) × ℕ) × ℕ =>
      marked z.1.1.1 z.1.1.2 z.1.2 z.2) := by circuit
  have b : Budget (fun j : Tick (slots u) => unit (u j.1)) := fun _ => unit_budget _
  exact (Fixed.enumerate Fixed.var.fst.fst.snd.fst e
    (fun j : Tick (slots u) => (titled (u j.1),j.2.val)) b
    (fun j => unit_slots (p₀ j.1))).thenFixed (show Fixed F number by unfold number; circuit) b

theorem pay_index :
    Paid F (fun i => book (u i)) (fun i => index (book (u i))) (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  have a := Paid.input.pair (pay_levels p₀)
  exact (Fixed.var.snd.paid _ b).pair ((a.seq (pay_sorted p₀)).pair
    ((pay_next p₀).pair (a.seq (pay_spine p₀))))

end NR15.Tier.Fold
