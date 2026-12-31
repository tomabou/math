import NR53.WindowOrder
import NR53.WindowHierarchy

/-! Charge initialization, composition and the stable-position conversion, including the explicit inverse table. Each transformation uses one linear pass up to constant factors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem init_paid (q : X → ℕ) (d : Fixed F q) (x : I → X) (v : Budget T)
    (e : ∀ i, (q (x i):ℝ) ≤ T i) :
    Paid F x (fun i => initial (q (x i))) T := by
  have a := d.payTab (Fixed.num 0) Fixed.right x v e
  exact a.pair a

abbrev Compose := ℕ × Order × Order

theorem comp_paid (x : I → Compose) (v : Budget T) (e : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => comp (x i).1 (x i).2.1 (x i).2.2) T := by
  have h := (Fixed.var (F:=F) (X:=Compose)).fst
  have p := Fixed.var (F:=F) (X:=Compose × ℕ)
  have a := p.fst.snd.fst
  have z := p.fst.snd.snd
  exact (h.payTab (.num 0) (z.fst.get (a.fst.get p.snd)) x v e).pair
    (h.payTab (.num 0) (a.snd.get (z.snd.get p.snd)) x v e)

theorem stable_paid (x : I → Seats.Query) (v : Budget T)
    (e : ∀ i, ((x i).1.1:ℝ) ≤ T i) (b : ∀ i, (((x i).1.2+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => stable (x i).1.1 (x i).1.2 (x i).2) T := by
  have h := Seats.paid (F:=F) x v e b
  have y := Fixed.var (F:=F) (X:=ℕ × Seats.Layout)
  have a := Fixed.var (F:=F) (X:=(ℕ × Seats.Layout) × ℕ)
  exact (Paid.input.fst.fst.pair h).seq (Paid.input.snd.snd.fst.pair
    (y.fst.payTab (.num 0) ((a.fst.snd.snd.snd.get a.snd).dec (.num 1)) _ v e))

end NR53.Windows
