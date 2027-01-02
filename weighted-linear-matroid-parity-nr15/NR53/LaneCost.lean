import NR53.LaneState

/-! Pay for the histograms, light flags, shifted entries and priorities. The program performs a constant number of scalar passes over the axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Reserve Nested
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : I → X} {n m : ℕ} {j : X → ℕ}
  {a b : X → Mem ℕ} {r₀ : X → Mem ℤ} {p₀ : X → Mem (Pile F)}
  {c : X → Reserve.Config F} {d : X → Data F} {h : X → ℕ}

theorem paid_tally {N : I → ℕ} {G : I → Mem ℕ} (l : Paid F x N T)
    (g : Paid F x G T) (v : Budget T) (e : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => tally (N i) (G i)) T := by
  apply (l.pair g).seq
  have a := Fixed.var (F:=F) (X:=ℕ × Mem ℕ)
  have y := Fixed.var (F:=F) (X:=((ℕ × Mem ℕ) × ℕ) × Seats.Pair)
  have k := y.fst.fst.snd.get y.fst.snd
  have s := y.snd.fst.get k
  exact (a.fst.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
    ((y.snd.fst.put k (s.inc (Fixed.num 1))).pair (y.snd.snd.put y.fst.snd s)) _ v e).fst

theorem paid_flags {C : I → Reserve.Config F} {D : I → Data F}
    (w : Paid F x C T) (u : Paid F x D T) (v : Budget T)
    (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => lightFlags (C i) (D i)) T := by
  have l := w.snd.snd.fst
  have k := w.seq (Fixed.var.snd.snd.fst.payTab (.num 0)
    (fixed_stageKey Fixed.left Fixed.right) _ v e)
  have p := paid_tally l k v e
  have a := paid_tally l u.snd.fst v e
  apply (w.pair (u.snd.fst.pair (k.pair (p.pair a)))).seq
  let Y := Reserve.Config F × Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ
  have r := Fixed.var (F:=F) (X:=Y × ℕ)
  have q := r.fst.snd
  have f := wide_at_cost r.fst.fst.fst r.snd
  have s := q.snd.snd.fst.get (q.snd.fst.get r.snd)
  have t := q.snd.snd.snd.get (q.fst.get r.snd)
  exact Fixed.var.fst.snd.snd.fst.payTab (.bit false)
    (f.neg.both (s.lt ((Fixed.num 2).times t)).neg) _ v e

theorem instructions_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (LaneInput F) (Instructions F)) (C : ℕ), ∀ a : LaneInput F,
      ∃! y : Instructions F × ℕ, Returns p a y.1 y.2 ∧ y.1 = instructions a ∧
        y.2 ≤ C*(a.1.2.2.1+1) := by
  let T := fun i : LaneInput F => (i.1.2.2.1:ℝ)+1
  have v : Budget T := fun _ => by simp [T]
  have e (i : LaneInput F) : (i.1.2.2.1:ℝ) ≤ T i := by simp [T]
  have l := Paid.input (F:=F) (a:=fun i : LaneInput F => i) (T:=T)
  have f := paid_flags l.fst l.snd.fst v e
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
