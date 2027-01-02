import NR53.PostSteps
import NR53.PostReturn
import NR15.Flag.Span

/-! Direct execution of the adaptive short postorder. There is no
compression hypothesis. In particular adjacent slots need not have
the same normalized pivot. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Rearm
open NR53 Replace Adaptive Elim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {s : ℝ}

abbrev Frame (F : Type) := Schedule × Guides × ℕ × Mem F

def table (F : Type) [Field F] [DecidableEq F] (q : I → Schedule) :
    Adaptive.Table F Guides Schedule I := ⟨q,fun i => (q i).2.1,fun i => step (q i)⟩

theorem paid_choice (x : I → Frame F) (p : ∀ i, 0 < (x i).1.2.1) :
    Paid F x (fun i => (step (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2).1)
      (fun i => ((x i).1.2.1:ℝ)) := by
  let q : I → Settings := fun i =>
    ((x i).1.2.1,fun _ => make (x i).2.1 ((x i).1.2.2.1 (x i).2.2.1))
  have h := Budget.of_nat p
  have v := Fixed.var (F:=F) (X:=Frame F)
  have w := v.snd.fst
  have k := v.fst.snd.snd.fst.get v.snd.snd.fst
  have b := (Fixed.num 0).pair (w.fst.pair (k.snd.fst.pair (k.snd.snd.pair w.snd)))
  have a : Paid F x (fun i => ((q i,(x i).1.2.2.2),(x i).2.2)) (fun i => ((x i).1.2.1:ℝ)) :=
    (((v.fst.snd.fst.pair b.empty).pair v.fst.snd.snd.snd).pair v.snd.snd).paid x h
  exact a.seq (paid_ballot _ p)

theorem paid_step (q : I → Schedule) (p : ∀ i, 0 < (q i).2.1) :
    (table F q).Calls := by
  let J := I × Guides × ℕ × Mem F
  let x := fun i : J => (q i.1,i.2)
  let T := fun i : J => ((q i.1).2.1:ℝ)
  have h : Budget T := Budget.of_nat (fun i => p i.1)
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have u := paid_choice x (fun i => p i.1)
  have v := Fixed.var (F:=F) (X:=Frame F)
  have g := (v.fst.snd.snd.fst.get v.snd.snd.fst).paid x h
  have m := (a.fst.snd.fst.pair (a.snd.fst.pair (g.pair u.fst))).seq
    (paid_amend _ (fun i => p i.1))
  have z := Fixed.var (F:=F) (X:=Frame F × Guides)
  exact u.pair ((a.pair m).thenFixed
    ((z.fst.snd.snd.fst.lt z.fst.fst.fst).by_test z.snd z.fst.snd.fst) h)

/-- Pad for the number of operations even if it exceeds the width.
Return the actual raw report, including inactive slots and the final
postorder guides. -/
theorem paid_adaptive (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : I → Adaptive.Input F) (pos : ∀ i, 0 < (x i).1.1) (u : ∀ i, 0 < (x i).1.2.1) :
    Paid F x (fun i => Adaptive.solve (x i))
      (fun i => WideChoice.tariff s (x i).1.1 ((x i).1.1+(x i).1.2.1)) := by
  let q := fun i => (x i).1
  let n := fun i => (x i).1.1
  let A : Adaptive.Table F Guides Schedule I := { table F q with t := fun i => n i + (q i).2.1 }
  have h : Dense F s n A.t := ⟨P,hs,pos,fun _ => Nat.le_add_right _ _⟩
  have y := Paid.input (F:=F) (a:=x) (T:=WideChoice.invoice s n A.t)
  have v := Fixed.var (F:=F) (X:=Adaptive.Input F)
  have w := Fixed.var (F:=F) (X:=(Adaptive.Input F × ℕ) × ℕ)
  have z := v.fst.fst.payRect v.fst.snd.fst
    ((w.fst.fst.snd.snd.get w.fst.snd).get w.snd) x h.limit
    (fun i => extra_space (pos i) hs.le)
  have a : A.Calls := by
    have u' := paid_step (F:=F) q u
    unfold Adaptive.Table.Calls at u' ⊢
    exact u'.mono (fun i => Nat.cast_le.mpr (Nat.le_add_left _ _))
  have b := (v.fst.fst.inc v.fst.snd.fst).paid x h.limit
  have r := (y.fst.fst.pair (b.pair (y.fst.pair (y.snd.fst.pair z)))).seq
    (Adaptive.Table.paid (fun i => Adaptive.data (x i)) (fun i => (x i).2.1) h a
      (((Fixed.int 0).empty).pair (Fixed.bit false).empty))
  apply r.congr
  intro i
  refine same_width (f:=step (x i).1) (V:=Adaptive.data (x i)) (t:=2*(x i).1.2.1) _
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) ?_ ?_
  · intro u j z k l
    exact pad_ballot ((x i).1.2.1,fun _ => make u ((x i).1.2.2.1 j)) (x i).1.2.2.2 j z k
      (by dsimp;omega)
  · intro j k l
    have h : (x i).1.2.1 ≤ k := by omega
    by_cases w : j < (x i).1.1 <;> simp [Adaptive.data,rectangle,tab,w,Nat.not_lt.mpr h]

end NR15.Flag.Rearm
