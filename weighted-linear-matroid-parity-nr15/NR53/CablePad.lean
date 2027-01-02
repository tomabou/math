import NR53.CableProgram
import NR53.PadNew

/-! A scan over one axis of the report has one scalar update at each step. The same cost model charges all array reads in an individual query. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
namespace Delayed
open Adaptive
variable [DecidableEq F] {s : ℝ}

theorem fixed_tick {x : X → Item} {v : X → Change F} {i k : X → ℕ} {u : X → Track F}
    (px : Fixed F x) (pv : Fixed F v) (pi : Fixed F i) (pk : Fixed F k) (pu : Fixed F u) :
    Fixed F (fun a => tick (x a) (v a) (i a) (k a) (u a)) := by
  have h := pu.fst.plus (px.snd.get pi)
  have e := pi.eq pv.fst
  have y := (px.fst.fst.get pi).branch (e.by_test (h.plus px.fst.snd.snd)
    (h.minus px.fst.snd.snd)) pu.fst
  have q := (e.by_test (Fixed.lit 1) (Fixed.lit 0)).sub (pv.snd.get pi)
  exact y.pair (pu.snd.put pk ((h.minus px.fst.snd.fst).pair q))

theorem fixed_query {v : X → Log F} {i k : X → ℕ} {t u : X → ℤ}
    (p : Fixed F v) (a : Fixed F k) (m : Fixed F i) (h : Fixed F t) (g : Fixed F u) :
    Fixed F (fun j => query (v j) (k j) (i j) (t j) (u j)) := by
  have w := (p.snd.get m).get a
  have r := (h.le w.fst).both (g.le w.fst).neg
  apply ((m.eq (p.fst.get a).fst).by_test (.lit 1) (r.branch w.snd (.lit 0))).congr
  intro j
  simp [query]

theorem paid_track (x : I → Page F × ℕ) (h : ∀ i, 0 < (x i).1.1.1.1) :
    Paid F x (fun i => (track (x i).1 (x i).2 (x i).1.1.1.1).2)
      (fun i => ((x i).1.1.1.1:ℝ)) := by
  have v := Fixed.var (F:=F) (X:=Page F × ℕ)
  have w := Fixed.var (F:=F) (X:=((Page F × ℕ) × ℕ) × Track F)
  have init := (v.fst.fst.snd.fst.fst.get v.snd).pair
    (((Fixed.int 0).pair (Fixed.lit 0)).empty)
  have u := w.fst.fst.fst
  have r := fixed_tick (u.fst.fst.snd.snd.fst.get w.fst.snd) (u.snd.get w.fst.snd)
    w.fst.fst.snd w.fst.snd w.snd
  exact (v.fst.fst.fst.fst.payScan init r x (Budget.of_nat h) (fun _ => le_rfl)).snd

/-! The index for intermediate queries adds only a rectangular scan of the compressed report. -/
theorem paid_book (x : I → Page F) (h : ∀ i, 0 < (x i).1.1.1)
    (t : ∀ i, 0 < (x i).1.1.2.1) :
    Paid F x (fun i => logBook (x i))
      (fun i => ((x i).1.1.1:ℝ)*(x i).1.1.2.1) := by
  let n := fun i => (x i).1.1.2.1
  let k := fun i => (x i).1.1.1
  let T := fun i => (k i:ℝ)*n i
  have b : Budget T := fun i => one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (h i)) (Nat.one_le_cast.mpr (t i))
  have v := Fixed.var (F:=F) (X:=Page F)
  refine (v.snd.paid x b).pair (Paid.tabulate (n:=n) (U:=fun i => (k i:ℝ))
    (f:=fun i j => (track (x i) j (k i)).2)
    b (Budget.of_nat h) 1 (fun i => by dsimp [T];push_cast;ring_nf;exact le_rfl)
    (v.fst.fst.snd.fst.paid x b) (((Fixed.int 0).pair (Fixed.lit 0)).empty.paid x b) ?_)
  exact paid_track _ (fun i => h i.1)

/-! Charge batched changes and their log also for runs exceeding the number of physical axes. -/
theorem paid_more (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : I → Task F) (pos : ∀ i, 0 < (x i).1.1) (u : ∀ i, 0 < (x i).1.2.1) :
    Paid F x (fun i => solve (x i))
      (fun i => WideChoice.tariff s (x i).1.1 ((x i).1.1+(x i).1.2.1)) := by
  let q := fun i => (x i).1
  let n := fun i => (x i).1.1
  let A : Adaptive.Table F Guides Line I := { table F q with t := fun i => n i + (q i).2.1 }
  have h : Dense F s n A.t := ⟨P,hs,pos,fun _ => Nat.le_add_right _ _⟩
  have y := Paid.input (F:=F) (a:=x) (T:=WideChoice.invoice s n A.t)
  have v := Fixed.var (F:=F) (X:=Task F)
  have w := Fixed.var (F:=F) (X:=(Task F × ℕ) × ℕ)
  have z := v.fst.fst.payRect v.fst.snd.fst
    ((w.fst.fst.snd.snd.get w.fst.snd).get w.snd) x h.limit
    (fun i => extra_space (pos i) hs.le)
  have a : A.Calls := by
    have u' := paid_step (F:=F) q u
    unfold Adaptive.Table.Calls at u' ⊢
    exact u'.mono (fun i => Nat.cast_le.mpr (Nat.le_add_left _ _))
  have b := (v.fst.fst.inc v.fst.snd.fst).paid x h.limit
  have r := (y.fst.fst.pair (b.pair (y.fst.pair (y.snd.fst.pair z)))).seq
    (Adaptive.Table.paid (fun i => data (x i)) (fun i => (x i).2.1) h a
      (((Fixed.int 0).empty).pair (Fixed.bit false).empty))
  apply r.congr
  intro i
  refine same_width (f:=step (x i).1) (V:=data (x i)) (t:=2*(x i).1.2.1) _
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) ?_ ?_
  · intro u j z k l
    exact pad_ballot ((x i).1.2.1,fun _ => direct (x i).1.2.1 u ((x i).1.2.2.1 j)) (x i).1.2.2.2 j z k
      (by dsimp;omega)
  · intro j k l
    have h : (x i).1.2.1 ≤ k := by omega
    by_cases w : j < (x i).1.1 <;> simp [data,rectangle,tab,w,Nat.not_lt.mpr h]

end Delayed

end NR53.Replace
