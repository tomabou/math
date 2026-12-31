import NR53.Cabinet

/-! Composing the scans and writing the new rectangular tables. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F]
variable {I : Type*} {x : I → Cabinet F} {m : I → Mid F}
  {z : I → MapData F} {d : I → ℕ}

abbrev Writing (F : Type) := Cabinet F × MapData F × ℕ

theorem paid_arm (x : I → Cabinet F) :
    Paid F x (fun i => armed (x i)) (fun i => visitTime (x i).1) := by
  have a : Budget (fun i => visitTime (x i).1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have b := Paid.input (F := F) (a := x) (T := fun i => visitTime (x i).1)
  have u := Fixed.var (F := F) (X := Cabinet F)
  have v := Fixed.var (F := F) (X := Cabinet F × ℕ)
  have l := (v.fst.snd.get v.snd).fst
  have r := u.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    (.by_test (l.eq (.num 0)) v.fst.fst.fst.snd.snd.fst l) x a
    (fun i => (aspect_box _).2.1.trans (smaller _))
  exact b.fst.fst.fst.pair (b.fst.fst.snd.fst.pair (b.fst.fst.snd.snd.fst.pair r))

theorem paid_shiftAll :
    Paid F (fun i => (x i,z i,d i)) (fun i => shiftAll (x i) (z i) (d i))
      (fun i => visitTime (x i).1) := by
  let j := fun i => (x i,z i,d i)
  have a : Budget (fun i => visitTime (x i).1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have u := Fixed.var (F := F) (X := Writing F)
  have w := Fixed.var (F := F) (X := (Writing F × ℕ) × Mem Bool)
  have l (i : I) : ((x i).1.1.1.1.1.1:ℝ) ≤ visitTime (x i).1 :=
    (aspect_box _).2.1.trans (smaller _)
  have t := u.fst.fst.fst.fst.fst.fst.fst.payScan (Fixed.bit false).empty
    (w.snd.put (badMark_cost w.fst.fst.fst.fst.fst.fst.fst w.fst.fst.snd.fst w.fst.snd)
      (Fixed.bit true)) j a l
  let f := fun i => (j i,blocked (x i).1.1.1.1 (z i))
  have y := Fixed.var (F := F) (X := Writing F × Mem Bool)
  have v := Fixed.var (F := F) (X := (Writing F × Mem Bool) × ℕ)
  have b := y.fst.fst.fst.fst.fst.fst.fst.fst.payTab ((Fixed.bit false).pair blank_cost)
    (install_cost v.fst.snd v.fst.fst.fst.fst.fst.fst.fst v.fst.fst.snd.fst v.fst.fst.snd.snd v.snd
      (v.fst.fst.fst.snd.get v.snd)) f a l
  exact ((u.fst.fst.pair u.snd).paid j a |>.seq paid_send).pair ((Paid.input.pair t).seq b)

theorem paid_climb (x : I → Cabinet F) :
    Paid F x (fun i => climb (x i)) (fun i => visitTime (x i).1) := by
  have v := (paid_arm x).seq ((travel_cost _).mono (fun i => smaller (x i).1))
  exact (Paid.input.pair v).seq paid_shiftAll

theorem paid_restoreAll (m : I → Mid F) :
    Paid F m (fun i => restoreAll (m i)) (fun i => visitTime (m i).1) := by
  have a : Budget (fun i => visitTime (m i).1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have b (i) := aspect_box (m i).1.1.1.1
  have w (i) := smaller (m i).1
  have u := Fixed.var (F := F) (X := Mid F)
  have v := Fixed.var (F := F) (X := Mid F × ℕ)
  have q := Fixed.var (F := F) (X := (Mid F × ℕ) × ℕ)
  have k := u.fst.fst.fst.fst.fst
  have f := v.fst.fst.fst.fst.fst
  have g := q.fst.fst.fst.fst.fst.fst
  have l (i) := (b i).2.1.trans (w i)
  have e := k.fst.payTab (.num 0) (fromPin_cost f v.fst.snd v.snd) m a l
  have h := k.fst.payTab (.lit 0) (undoRow_cost f v.fst.snd f.snd.snd.snd v.snd) m a l
  have r := k.fst.payTab blank_cost (pop_cost v.fst.snd v.snd) m a l
  have c := k.snd.payRect k.fst (undoAt_cost g q.fst.fst.snd q.fst.snd q.snd) m a
    (fun i => ⟨(b i).1.trans (w i),l i,(b i).2.2.trans (w i)⟩)
  have t := u.fst.snd.fst.payRect k.fst (undoRow_cost g q.fst.fst.snd
    (q.fst.fst.fst.snd.snd.get q.fst.snd) q.snd) m a (fun i => by
      have z : ((m i).1.1.1.1.1.1+1:ℝ)*((m i).1.2.1+1:ℝ) ≤ visitTime (m i).1 :=
        le_add_of_nonneg_left (zero_le_one.trans (aspect_bound _))
      have hz : (0:ℝ) ≤ ((m i).1.2.1:ℝ)*(m i).1.1.1.1.1.1 := by positivity
      exact ⟨by nlinarith,l i,by nlinarith⟩)
  have y := (k.paid m a).pair (e.pair (c.pair h))
  have p := (u.fst.paid m a)
  exact (((y.pair p.fst.fst.snd).pair p.fst.snd).pair (p.snd.fst.pair t)).pair r

theorem paid_tick (x : I → Cabinet F) :
    Paid F x (fun i => tick (x i)) (fun i => visitTime (x i).1) := by
  have a : Budget (fun i => visitTime (x i).1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have v := (paid_climb x).seq (paid_restoreAll _)
  have u := Fixed.var (F := F) (X := Cabinet F × Cabinet F)
  exact (Paid.input.pair v).thenFixed (.by_test
    (u.fst.fst.fst.snd.snd.fst.eq (.num 0)) u.fst u.snd) a

end NR53.Front
