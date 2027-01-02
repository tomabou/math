import NR15.Flag.Drift
import NR53.PaidSplit

/-! Compilation of chronological reads, factors and reflections.
No read value, drift or matrix-exponent parameter is supplied to
the algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Panel
open NR53 PartialMove
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

def bill (δ : ℝ) (x : Order F) (s : ℕ) := fee δ (half x) s (cols x)

theorem fixed_blank {X : Type} : Fixed F (fun _ : X => blank F) := by
  have f := (Fixed.lit (F:=F) (X:=X) 0).empty
  have w := (Fixed.num 0).pair (f.pair f)
  exact w.pair w

theorem paid_pack (x : I → Order F × ℕ) (p : ∀ i, 0 < cols (x i).1) :
    Paid F x (fun i => pack (cols (x i).1) (op (x i).1 (x i).2)
      (base (x i).1 (x i).2)) (fun i => (cols (x i).1:ℝ)) := by
  have b := Budget.of_nat p
  have e := Fixed.var (F:=F) (X:=Order F × ℕ)
  have a := e.fst.snd.fst.get e.snd
  have v := Fixed.var (F:=F) (X:=(Order F × ℕ) × ℕ)
  have g := v.fst.seq a
  have d := v.fst.fst.snd.snd.get v.fst.snd
  have c := (g.fst.snd.fst.get v.snd).add ((g.fst.snd.snd.get v.snd).mul
    ((d.get v.snd).get g.fst.fst))
  have r := (g.snd.snd.fst.get v.snd).add ((g.snd.snd.snd.get v.snd).mul
    ((d.get g.snd.fst).get v.snd))
  have t := e.fst.fst.snd
  have u := t.payTab (.lit 0) c x b (fun _ => le_rfl)
  have w := t.payTab (.lit 0) r x b (fun _ => le_rfl)
  have z := a.paid x b
  exact (z.fst.fst.pair (u.pair z.fst.snd.snd)).pair (z.snd.fst.pair (w.pair z.snd.snd.snd))

theorem paid_list (a : 0 ≤ δ) (x : I → Order F) (s : I → ℕ)
    (v : ∀ i, Plan (x i) (s i)) :
    Paid F x (fun i => list (x i)) (fun i => bill δ (x i) (s i)) := by
  let n := fun i => length (x i)
  have t : Budget (fun i => bill δ (x i) (s i)) := fun i => (v i).budget a
  have u := Budget.of_nat (fun i => (v i).wide)
  have w := (Fixed.var (F:=F) (X:=Order F)).fst.fst.snd
  refine Paid.tabulate (n:=n) (f:=fun i j => pack (cols (x i)) (op (x i) j)
    (base (x i) j)) t u 1 (fun i => ?_) (w.paid x t) (fixed_blank.paid _ t) ?_
  · rw [Nat.cast_one,one_mul]; exact ((v i).panel a).2.2
  exact paid_pack _ fun j => (v j.1).wide


def read (x : Order F) : Pair F :=
  if length x = 0 then (fun _ _ => 0,fun _ _ => 0) else factors x

theorem Plan.read {x : Order F} {s : ℕ} (v : Plan x s) :
    Factors (fun _ _ => 0) (list x) 0 (length x) (cols x) (Panel.read x) := by
  by_cases e : length x = 0
  · rw [e]
    constructor <;> intro i l <;> omega
  rw [Panel.read,ite_eq_right e]
  exact v.found

theorem paid_read (a : 0 < δ) (x : I → Order F) (s : I → ℕ)
    (v : ∀ i, Plan (x i) (s i)) :
    Paid F x (fun i => read (x i)) (fun i => bill δ (x i) (s i)) := by
  let t := fun i => bill δ (x i) (s i)
  have b : Budget t := fun i => (v i).budget a.le
  have f := Fixed.var (F:=F) (X:=Order F)
  have k := f.fst.fst.snd
  apply Paid.test (p:=fun i => length (x i) = 0) b ((k.eq (.num 0)).paid x b)
  · have z := (Fixed.lit (F:=F) (X:=Order F) 0).empty.empty
    let w := fun i : {i // length (x i) = 0} => x i.1
    apply ((z.pair z).paid w (fun i => b i.1)).congr
    intro i; rw [read,ite_eq_left i.property]
  let I' := {i // length (x i) ≠ 0}
  let y := fun i : I' => x i
  have h : Dense F (9/4+δ/2) (fun i : I' => length (y i)) (fun i => cols (y i)) :=
    ⟨square_product F _ (by positivity),by linarith,fun i => Nat.pos_of_ne_zero i.property,
      fun i => (v i).cap.inner.trans (v i).flat⟩
  have d := paid_list a.le y (fun i => s i) (fun i => v i)
  have q := ((k.pair f.fst.snd).paid y (fun i => b i.1)).pair d
  have z := (Fixed.lit (F:=F) (X:=(ℕ × ℕ) × Mem (Op F)) 0).empty.empty
  let input := fun i => ((length (y i),cols (y i)),list (y i))
  have g := PartialMove.result_cost (x:=input) h Paid.input.fst.fst Paid.input.fst.snd
    (z.paid input h.limit) Paid.input.snd
  have u := g.mono (U:=fun i : I' => t i.1) (fun i => (v i.1).cap.reads a (cols (x i.1)))
  apply (q.seq u).congr
  intro i; rw [read,ite_eq_right i.property]; rfl


def output (x : Order F) := assemble x (read x)
def run (x : Order F) := (read x,output x)

theorem correct {x : Order F} {s i j : ℕ}
    (v : Plan x s) (l : i < rows x) (r : j < cols x) :
    output x i j = value x (length x) i j := by
  by_cases e : length x = 0
  · rw [output,assemble,add,rectangle_in _ l r,applyTo,wide,job,rectangle_in _ l r]
    dsimp only
    rw [e,start]
    simp [dot]
  rw [output,read,ite_eq_right e]
  exact v.correct l r

theorem readings {x : Order F} {s i j t : ℕ}
    (v : Plan x s) (u : t < length x) (l : i < cols x) (r : j < cols x) :
    (run x).1.1 t i = vec (op x t) (value x t) i ∧
    (run x).1.2 t j = cov (op x t) (value x t) j := by
  have p := (Nat.zero_le _).trans_lt u
  rw [run,read,ite_eq_right p.ne']
  exact ⟨v.col u l,v.row u r⟩

theorem paid_apply (a : 0 < δ) (x : I → Order F × Pair F) (s : I → ℕ)
    (v : ∀ i, Plan (x i).1 (s i)) :
    Paid F x (fun i => applyTo (x i).1 (x i).2) (fun i => bill δ (x i).1 (s i)) := by
  have b : Budget (fun i => bill δ (x i).1 (s i)) := fun i => (v i).budget a.le
  have e := Fixed.var (F:=F) (X:=Order F × Pair F)
  have z := Fixed.var (F:=F) (X:=((Order F × Pair F) × ℕ) × ℕ)
  have h := e.fst.fst.fst.fst
  have m := h.times h
  have d := e.fst.fst.fst.snd
  have tr := Fixed.payRect m d ((z.fst.fst.snd.fst.get z.snd).get z.fst.snd) x b
    (fun i => box_le (v i).tall (v i).wide le_rfl ((v i).cap.inner.trans (v i).flat)
      ((v i).area a.le))
  have j := ((m.pair d).paid x b).pair (tr.pair (e.snd.snd.paid x b))
  have q := (j.pair (e.fst.fst.snd.paid x b)).pair (h.paid x b)
  exact q.seq (paid_wide a (fun i => job (x i).1 (x i).2) (fun i => half (x i).1) s
    (fun i => cols (x i).1) (fun _ => rfl) (fun i => (v i).cap) (fun i => (v i).flat))


theorem paid_add (a : 0 ≤ δ) (x : I → Order F × Grid F) (s : I → ℕ)
    (v : ∀ i, Plan (x i).1 (s i)) :
    Paid F x (fun i => add (x i).1 (x i).2) (fun i => bill δ (x i).1 (s i)) := by
  have b : Budget (fun i => bill δ (x i).1 (s i)) := fun i => (v i).budget a
  have m := (Fixed.var (F:=F) (X:=Order F × Grid F)).fst.fst
  have z := Fixed.var (F:=F) (X:=((Order F × Grid F) × ℕ) × ℕ)
  have p := z.fst.fst
  have c := p.fst.snd.snd.get p.fst.fst.fst.snd
  have key := ((c.get z.fst.snd).get z.snd).add ((p.snd.get z.fst.snd).get z.snd)
  exact Fixed.payRect (m.fst.fst.times m.fst.fst) m.snd key x b
    (fun i => box_le (v i).tall (v i).wide le_rfl le_rfl ((v i).area a))

theorem paid_run (a : 0 < δ) (x : I → Order F) (s : I → ℕ)
    (v : ∀ i, Plan (x i) (s i)) :
    Paid F x (fun i => run (x i)) (fun i => bill δ (x i) (s i)) := by
  have g := paid_read a x s v
  have h := (Paid.input.pair g).seq (paid_apply a _ s v)
  exact g.pair ((Paid.input.pair h).seq (paid_add a.le _ s v))

end NR15.Flag.Panel

