import NR53.PinQueueSmall
import NR53.SparsePressReady
import NR53.PeelCosts

/-! Drop all dense columns. On a two-axis record the only coefficient read by the basis change has already been saved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel
open Wedge Spin Spin.Fold Replace
open Phys.Reader.Collect.Splitter
open scoped Classical
variable {F : Type} [Field F] {n k i j : ℕ}
  {t u : Replace.Packet F} {y : Item F} {w : State F} {p : Mem ℤ}
  {X : Type} {ι : Type*} {T : ι → ℝ}

def projected (w : State F) : State F := (Restart.clearPacket w.1,w.2)

def smallStep (n : ℕ) (x : Directive) (u : Info F) (w : State F) : State F :=
  if u.1 then openPair (x,fun _ => u.2.2) u.2.1 w else
    ((w.1.1+1,(n,store w.1.2.1.2 w.1.1 x),w.1.2.2),w.2)

theorem projected_step (n : ℕ) (y : Item F) (w : State F) :
    smallStep n y.1 (report n y).2 (projected w) =
    projected (action n y (advise n y) w) := by
  by_cases h : check n y = true
  · simp only [smallStep,report,h,ite_true,projected,action,advise,openPair,updateRow,updateFee]
  simp only [smallStep,report,Bool.eq_false_iff.mpr h,projected,action,advise,Bool.false_eq_true,
    ite_false,Restart.clearPacket,put]

def leanWalk (n : ℕ) (t : Book F) (p : Mem ℤ) :=
  scan (((0,(n,t.2.1.2),fun _ _ => 0),(fun _ => (0,1,0)),p) : State F)
    (fun k => smallStep n (t.2.1.2 k) (t.2.2 k))

theorem projected_walk (h : k ≤ t.1) :
    leanWalk n (compact n t) p k = projected (walk n t p (marks n t) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change smallStep n (t.2.1.2 k) ((compact n t).2.2 k) (leanWalk n (compact n t) p k) =
      projected (action n (fetch t k) (marks n t k) (walk n t p (marks n t) k))
    rw [ih (by omega),marks,tab_in _ _ h]
    simp only [compact,tab_in _ _ (show k < t.1 from h)]
    exact projected_step ..

/-! A single fixed-cost action per compact record updates the tableau transformation and the retained headers. -/
section
variable [DecidableEq F] {N : X → ℕ} {D : X → Directive} {Y : X → Info F} {Z : X → State F}

theorem fixed_small (c : Fixed F N) (d : Fixed F D) (a : Fixed F Y) (z : Fixed F Z) :
    Fixed F (fun x => smallStep (N x) (D x) (Y x) (Z x)) := by
  have t := fixed_open (d.pair a.snd.snd.empty) a.snd.fst z
  have p := z.fst.fst
  have b := c.pair (z.fst.snd.fst.snd.put p d)
  exact a.fst.branch t (((p.inc (.num 1)).pair (b.pair z.fst.snd.snd)).pair z.snd)

abbrev Brief (F : Type) := ℕ × Book F × Mem ℤ

theorem paid_leanWalk (a : ι → Brief F) (b : Budget T) (m : ∀ i, ((a i).2.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => leanWalk (a i).1 (a i).2.1 (a i).2.2 (a i).2.1.1) T := by
  have y := Fixed.var (F:=F) (X:=Brief F)
  have t := y.snd.fst
  have u := (Fixed.num 0).pair ((y.fst.pair t.snd.fst.snd).pair (Fixed.lit 0).empty.empty)
  have v := ((Fixed.num (X:=Brief F) 0).pair ((Fixed.lit (1:F)).pair (Fixed.lit 0))).empty
  have z := u.pair (v.pair y.snd.snd)
  have w := Fixed.var (F:=F) (X:=(Brief F × ℕ) × State F)
  have s := w.fst.fst
  have l := s.snd.fst.snd
  exact Fixed.payScan t.fst z (fixed_small s.fst (l.fst.snd.get w.fst.snd)
    (l.snd.get w.fst.snd) w.snd) a b m

theorem paid_projection (n : ι → ℕ) (t : ι → Replace.Packet F) (p : ι → Mem ℤ)
    (b : Budget T) (m : ∀ i, ((t i).1:ℝ) ≤ T i) :
    Paid F (fun i => ((n i,compact (n i) (t i),p i) : Brief F))
      (fun i => projected (finish (n i) (t i) (p i))) T :=
  (paid_leanWalk _ b m).congr (fun _ => projected_walk le_rfl)

end

end NR53.Branched.Reduce.Peel
