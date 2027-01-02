import NR53.SilentReadView

/-! The inferred header uses one lookup of a name, with its own charged time query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}

theorem paid_hidden (s : Paid F x S T) (a : Paid F x E T) (j : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => hiddenTitle (S i) (E i) (J i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  have p := (a.fst.snd.pair j).thenFixed (Fixed.left.get Fixed.right) g
  have r := (a.fst.fst.pair p).thenFixed (fixed_oldRead Fixed.left Fixed.right) g
  exact p.pair ((paid_nameAt s a.snd.snd r e).pair
    ((p.pair j).thenFixed (Fixed.left.eq Fixed.right) g))

theorem paid_present (s : Paid F x S T) (a : Paid F x E T)
    (d : Paid F x R T) (j : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => presentTitle (S i) (E i) (R i) (J i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  have r := (d.snd.pair j).thenFixed (Fixed.left.get Fixed.right) g
  have b := paid_isBegun s a.snd.fst j e
  have h := paid_hidden s a j e
  have v := Fixed.var (F:=F) (X:=Header × Bool × Header × ℕ)
  have z := v.snd.snd.snd.pair ((Fixed.num 0).pair (.bit false))
  exact (r.pair (b.pair (h.pair j))).thenFixed (Fixed.by_test (v.fst.snd.fst.eq (.num 0))
    (v.snd.fst.branch v.snd.snd.fst z) v.fst) g

end NR53.Reserve.Splice
