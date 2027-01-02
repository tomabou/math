import NR53.LiningWalk

/-! A flat child may have arbitrary width.  Mark its last release in the
same list as a small child, recovering its score from the old pile. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Reserve Nested
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : I → X} {n m : ℕ} {j : X → ℕ}
  {a b : X → Mem ℕ} {r₀ : X → Mem ℤ} {p₀ : X → Mem (Pile F)}
  {c : X → Reserve.Config F} {d : X → Data F} {h : X → ℕ}


def fullFlags (c : Reserve.Config F) (d : Data F) (p : Mem (Pile F)) (t : ℕ) :=
  let n := c.2.2.1
  let keys := tab 0 n (stageKey c)
  let parent := tally n keys
  let small := lightFlags c d
  tab false n fun i =>
    let j := keys i
    if small i then true else
      !wideAt c.1 i && oldAt c.1 j && decide (0 < (p j).1) && decide ((p j).1 = t) &&
        decide (1 < parent j) && decide ((p (d.2.1 i)).2.1 = 1)

def fullInstructions (a : LaneInput F) : Instructions F :=
  (priorityAt a.1 a.2.1 a.2.2.1,fullFlags a.1 a.2.1 a.2.2.2.2.1 a.2.2.2.2.2,
    materialShifts a.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)

def fullFlagsAt (x : Cabinet F) (n : ℕ) :=
  fullFlags (Look.setup x n (logFactor n)) (litData (hopBack x).1.1) x.2 (elapsed x)

theorem paid_fullFlags {C : I → Reserve.Config F} {D : I → Data F}
    {P : I → Mem (Pile F)} {H : I → ℕ}
    (w : Paid F x C T) (u : Paid F x D T) (l₀ : Paid F x P T) (r₀ : Paid F x H T)
    (v : Budget T) (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => fullFlags (C i) (D i) (P i) (H i)) T := by
  have l := w.snd.snd.fst
  have k := w.seq (Fixed.var.snd.snd.fst.payTab (.num 0)
    (fixed_stageKey Fixed.left Fixed.right) _ v e)
  have p := paid_tally l k v e
  have m := paid_flags w u v e
  apply (w.pair (u.snd.fst.pair (k.pair (p.pair (m.pair (l₀.pair r₀)))))).seq
  let Y := Reserve.Config F × Mem ℕ × Mem ℕ × Mem ℕ × Mem Bool × Mem (Pile F) × ℕ
  have r := Fixed.var (F:=F) (X:=Y × ℕ)
  have q := r.fst.snd
  have f := wide_at_cost r.fst.fst.fst r.snd
  have j := q.snd.fst.get r.snd
  have w := fixed_oldAt r.fst.fst.fst j
  have s := q.snd.snd.fst.get j
  have z := q.snd.snd.snd
  have t := (z.snd.fst.get j).fst
  have d := (z.snd.fst.get (q.fst.get r.snd)).snd.fst
  have b := (((((f.neg.both w).both ((Fixed.num 0).lt t)).both (t.eq z.snd.snd)).both
    ((Fixed.num 1).lt s)).both (d.eq (.num 1)))
  exact Fixed.var.fst.snd.snd.fst.payTab (.bit false)
    ((z.fst.get r.snd).branch (.bit true) b) _ v e

theorem full_instructions_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (LaneInput F) (Instructions F)) (C : ℕ), ∀ a : LaneInput F,
      ∃! y : Instructions F × ℕ, Returns p a y.1 y.2 ∧ y.1 = fullInstructions a ∧
        y.2 ≤ C*(a.1.2.2.1+1) := by
  let T := fun i : LaneInput F => (i.1.2.2.1:ℝ)+1
  have v : Budget T := fun _ => by simp [T]
  have e (i : LaneInput F) : (i.1.2.2.1:ℝ) ≤ T i := by simp [T]
  have l := Paid.input (F:=F) (a:=fun i : LaneInput F => i) (T:=T)
  have f := paid_fullFlags l.fst l.snd.fst l.snd.snd.snd.snd.fst l.snd.snd.snd.snd.snd v e
  have r := Fixed.var (F:=F) (X:=LaneInput F × ℕ)
  have n := (Fixed.var (F:=F) (X:=LaneInput F)).fst.snd.snd.fst
  have d := r.fst.snd.snd
  have t := (fixed_oldAt r.fst.fst.fst r.snd).both
    ((r.fst.snd.fst.snd.fst.get r.snd).eq r.snd)
  have b := d.fst.get r.snd
  have s := n.payTab (.num 0) (t.branch (r.fst.fst.snd.snd.fst.inc b) b)
    (fun i => i) v e
  have g := n.payTab ((Fixed.num 0).pair (.lit 0))
    (fixed_shiftCell r.fst.fst d.snd.fst d.snd.snd.fst d.snd.snd.snd r.snd)
    (fun i => i) v e
  obtain ⟨p,C,y⟩ := s.pair (f.pair g)
  refine ⟨p,C,fun a => ⟨p.run a,⟨rfl,(y a).1,?_⟩,fun z b => b.1.symm⟩⟩
  exact_mod_cast (show ((p.run a).2:ℝ) ≤ C*((a.1.2.2.1:ℝ)+1) from (y a).2)

end NR53.Front

