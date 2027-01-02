import NR15.Slope.Pay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}
  {Y U : Set (Fin n)} {j₁ : ℕ}
variable {y y₀ y₁ : Panel F}

abbrev Sheet (F : Type) := Move F × Ids
abbrev Address (F : Type) := (Sheet F × ℕ) × ℕ

def value (r : Address F) :=
  let v := r.1.1.1
  entry v.1.1 v.1.2.2 v.2.1 (v.1.2.1 v.2.1) r.1.2 (r.1.1.2.2 r.2)

theorem fixed_value : Fixed F (value (F:=F)) := by
  let x := Fixed.var (F:=F) (X:=Address F)
  let v := x.fst.fst.fst
  let i := x.fst.fst.snd.snd.get x.snd
  have a : Fixed F (fun r : Address F =>
      fund r.1.1.1.1.1 r.1.1.1.2.1) := by
    unfold fund Pencil.stack Pencil.pin Pencil.segment
    circuit
  have l : Fixed F (fun r : Address F =>
      side r.1.1.1.1.1 r.1.1.1.2.1) := by
    unfold side Pencil.pin Pencil.segment Pencil.dims
    circuit
  have c := Pencil.fixed_coeff a l i
  have j := v.fst.fst.fst.fst.snd.fst.get i
  have w := v.fst.snd.snd
  exact Fixed.by_test (x.fst.snd.eq (v.fst.snd.fst.get v.snd.fst))
    ((Fixed.by_test (i.eq j) (.lit 1) (.lit 0)).add c)
    (((w.get i).get x.fst.snd).add (c.mul ((w.get j).get x.fst.snd)))

theorem pay_move (v : ι → Move F) (b : Budget T) (e : ∀ i, (wide (v i):ℝ) ≤ T i)
    (h : ∀ i, ((v i).2.2:ℝ) ≤ T i) (l : ∀ i, ((v i).2.2:ℝ)*(arm (v i)).1 ≤ T i) :
    Paid F v (fun i => go (v i)) T := by
  have x := Paid.input (F:=F) (a:=v) (T:=T)
  have j := (show Fixed F (wide (F:=F)) by unfold wide Pencil.dims; circuit).paid v b
  have r : Paid F v (fun i => arm (v i)) T :=
    ((paid_head v b e).fst.pair j).seq (Handoff.pay_ids _ b e)
  have y := Fixed.var (F:=F) (X:=Sheet F)
  have s := (x.pair r).seq (y.fst.snd.snd.payRect y.snd.fst fixed_value _ b (fun i =>
    ⟨h i,(Nat.cast_le.mpr (Handoff.amount _ _)).trans (e i),l i⟩))
  have w := ((r.pair x.snd.snd).pair (x.fst.snd.snd.pair s)).seq (Handoff.pay_write false _ b l)
  exact (paid_open v b e).pair ((paid_slots v b e).pair w)


end NR15.Slope
