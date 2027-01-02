import NR53.DeckCells
import NR53.DeckCost

/-! Implement the physical contact and the private coefficient in a constant number of scalar tests and reads. The loops cover only the expanded rectangle. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
variable [DecidableEq F] {I : Type*} {T : I → ℝ} {X : Type}

open Pool
abbrev Frame (F : Type) := Deck × Grid F × Pool F × Pool F

theorem fixed_cell : Fixed F (fun i : (Frame F × ℕ) × ℕ =>
    i.1.1.1.cell i.1.1.2.1 i.1.1.2.2.1 i.1.1.2.2.2 i.1.2 i.2) := by
  have a := Fixed.var (F:=F) (X:=(Frame F × ℕ) × ℕ)
  have z := a.fst.fst
  have l := z.snd.snd.fst
  have r := z.snd.snd.snd
  have s := (a.fst.snd.lt l.fst.fst).both (l.snd.snd.snd.fst.get a.fst.snd)
  have t := (a.snd.lt r.fst.fst).both (r.snd.snd.snd.fst.get a.snd)
  have i := l.snd.snd.fst.get a.fst.snd
  have j := r.snd.snd.fst.get a.snd
  have m := z.fst.snd.get i
  have n := z.fst.snd.get j
  have x := (m.snd.snd.snd.fst).both (m.snd.fst.eq j)
  have y := (n.snd.snd.snd.fst).both (n.snd.fst.eq i)
  exact s.branch (t.branch (.lit 0) (x.branch (.lit (-1)) (.lit 0)))
    (t.branch (y.branch (.lit 1) (.lit 0))
      ((z.snd.fst.get m.snd.snd.snd.snd).get n.snd.snd.snd.snd))

theorem paid_table (d : I → Deck) (g : I → Grid F)
    (w : ∀ i b, Limit (d i) b (T i))
    (v : ∀ i, ((d i).t true:ℝ)*(d i).t false ≤ T i) :
    Paid F (fun i => (d i,g i)) (fun i => (d i).table (g i)) T := by
  have a := Fixed.var (F:=F) (X:=Frame F)
  have s := Paid.input (F:=F) (a:=fun i => (d i,g i)) (T:=T)
  have u := fun b => s.fst.seq (paid_pool d (fun i => w i b))
  apply (s.fst.pair (s.snd.pair ((u true).pair (u false)))).seq
  exact a.snd.snd.fst.fst.snd.payRect a.snd.snd.snd.fst.snd fixed_cell _
    (fun i => (w i true).one) (fun i => ⟨(w i true).count,(w i false).count,v i⟩)

end Deck
end NR53.Recovery
