import NR53.PeelTraverse
import NR53.FlipFixed

/-! A bounded program for a flagged record and for every entry of the transformed physical board. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type} {ι : Type*} {T : ι → ℝ}
  {j l p : ℕ} {μ : Fin n → Fin n} {π : Fin n → ℤ} {c h : Fin n}
variable {width ix jy : X → ℕ} {ixs : X → Item F} {tag : X → Bool × ℕ} {box : X → State F}
  {bd : X → Flip.Board F} {mp : X → Mem (ℕ × F × F)} {addr : X → Ids}

theorem fixed_open (a : Fixed F ixs) (b : Fixed F ix) (e : Fixed F box) :
    Fixed F (fun v => openPair (ixs v) (ix v) (box v)) := by
  have p := a.fst.fst
  have l := a.fst.snd.snd.snd.fst
  have f := e.snd.fst
  have z := e.snd.snd
  have c := a.snd.get b
  have g := (f.get b).snd
  have u := (f.get p).snd
  have d := (g.fst.sub (c.mul u.snd)).pair (g.snd.sub (c.mul u.fst))
  have t := (z.put p ((z.get p).plus l)).put b ((z.get b).minus l)
  exact e.fst.pair ((f.put b (p.pair d)).pair t)

theorem fixed_sample (g : Fixed F mp) (v : Fixed F bd) (a : Fixed F ix) (b : Fixed F jy) :
    Fixed F (fun x => sample (mp x) (bd x) (ix x) (jy x)) := by
  have p := g.get a
  have q := g.get b
  have h := (p.snd.fst.mul q.snd.fst).mul (Flip.fixed_cell v a b)
  have j := (p.snd.fst.mul q.snd.snd).mul (Flip.fixed_cell v a q.fst)
  have l := (p.snd.snd.mul q.snd.fst).mul (Flip.fixed_cell v p.fst b)
  have k := (p.snd.snd.mul q.snd.snd).mul (Flip.fixed_cell v p.fst q.fst)
  exact ((h.add j).add l).add k

/-! Cost of sparse publication. Both rectangular loops count writes, and the final copy only addresses the enumerated rows. -/
def height (x : Flip.Board F) := (enumerate x.2.1 x.1).1
def area (x : Flip.Board F) : ℝ := line (height x) * line x.1

theorem high {v : Flip.Board F} {C : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool}
    (g : Flip.Encodes v C s) : height v = Fintype.card {i // s i = true} := by
  have w : Lists v.2.1 n (enumerate v.2.1 v.1) := by rw [g.size];exact enumerate_spec _ _
  have c := Fintype.card_congr (Flip.ident (P:=fun i => s i = true) w (fun i => by rw [g.color]))
  rwa [Fintype.card_fin] at c

theorem area_ok (v : Flip.Board F) :
    1 ≤ area v ∧ (height v:ℝ) ≤ area v ∧ (v.1:ℝ) ≤ area v ∧
    (height v:ℝ) * v.1 ≤ area v := by
  have h := line_pos (height v)
  have y := line_pos v.1
  exact ⟨one_le_mul_of_one_le_of_one_le h y,(line_size _).trans
    (le_mul_of_one_le_right (zero_le_one.trans h) y),
    (line_size _).trans (le_mul_of_one_le_left (zero_le_one.trans y) h),
    mul_le_mul (line_size _) (line_size _) (by positivity) (zero_le_one.trans h)⟩

abbrev Sheet (F : Type) := Flip.Board F × Mem (ℕ × F × F)

theorem paid_grid (x : ι → Sheet F × Ids) (b : Budget T)
    (h : ∀ i, ((x i).2.1:ℝ) ≤ T i ∧ ((x i).1.1.1:ℝ) ≤ T i ∧
      ((x i).2.1:ℝ) * (x i).1.1.1 ≤ T i) :
    Paid F x (fun i => crop (x i).1.1 (x i).1.2 (x i).2) T := by
  have y := Fixed.var (F:=F) (X:=Sheet F × Ids)
  have v := Fixed.var (F:=F) (X:=((Sheet F × Ids) × ℕ) × ℕ)
  have z := v.fst.fst
  exact Fixed.payRect y.snd.fst y.fst.fst.fst
    (fixed_sample z.fst.snd z.fst.fst (z.snd.snd.get v.fst.snd) v.snd) x b h

theorem paid_output (x : ι → Sheet F) :
    Paid F x (fun i => output (x i).1 (x i).2) (fun i => area (x i).1) := by
  have h := fun i => area_ok (x i).1
  have b : Budget (fun i => area (x i).1) := fun i => (h i).1
  have q := Paid.input (F:=F) (a:=x) (T:=fun i => area (x i).1)
  have y := Fixed.var (F:=F) (X:=Sheet F)
  have z := Fixed.var (F:=F) (X:=Sheet F × ℕ)
  have e := Fixed.enumerate y.fst.fst (z.fst.fst.snd.fst.get z.snd) x b
    (fun i => (h i).2.2.1)
  have w := (q.pair e).seq (paid_grid _ b (fun i => (h i).2))
  exact q.fst.fst.pair (q.fst.snd.fst.pair ((e.pair w).seq
    (Flip.paid_write _ b (fun i => (h i).2.1))))

end NR53.Branched.Reduce.Peel
