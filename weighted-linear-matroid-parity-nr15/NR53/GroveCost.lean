import NR53.GroveAscend

/-! Charge the individual mask counts, integer logarithms, postorder scans and root enumeration. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {x : ι → Grove}

theorem count_eq (w : Grove) (i : ℕ) :
    totalN w.width (fun j => if w.mask i j then 1 else 0) = (w.area i).card := by
  rw [totalN,Fin.sum_univ_eq_sum_range (fun j => if w.mask i j then 1 else 0)]
  rw [area,card_filter]

theorem paid_level (x : ι → Grove × ℕ) :
    Paid F x (fun i => (x i).1.level (x i).2) (fun i => ((x i).1.width:ℝ)+1) := by
  let T := fun i => ((x i).1.width:ℝ)+1
  have b : Budget T := fun _ => by simp [T]
  have a := Fixed.var (F:=F) (X:=Grove × ℕ)
  have v := Fixed.var (F:=F) (X:=(Grove × ℕ) × ℕ)
  have y := a.fst.fst.snd.sumN
    (((v.fst.fst.snd.snd.fst.get v.fst.snd).get v.snd).ofBool) x b
    (fun _ => le_add_of_nonneg_right zero_le_one)
  have e : Paid F x (fun i => ((x i).1.area (x i).2).card) T :=
    y.congr (fun i => count_eq (x i).1 (x i).2)
  refine (e.thenFixed Fixed.var.asInt b).seq ⟨logLoop F,10,fun i => ?_⟩
  rw [logLoop_spec]
  refine ⟨rfl,?_⟩
  push_cast
  have h : (Nat.log 2 ((x i).1.area (x i).2).card:ℝ) ≤ ((x i).1.width:ℝ) :=
    Nat.cast_le.mpr ((Nat.log_le_self _ _).trans (area_le _ _))
  dsimp only [T]
  linarith

def overhead (w : Grove) : ℝ := (w.count+1:ℝ)*(w.width+w.count+1:ℝ)

theorem floor (w : Grove) : (w.count:ℝ)+1 ≤ w.overhead :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))

theorem enough (x : ι → Grove) : Budget (fun i => (x i).overhead) :=
  fun _ => (le_add_of_nonneg_left (by positivity)).trans (floor _)

theorem paid_levels (x : ι → Grove) :
    Paid F x (fun i => (x i).levels) (fun i => (x i).overhead) := by
  have a := Fixed.var (F:=F) (X:=Grove)
  have b := enough x
  exact Paid.tabulate (n:=fun i => (x i).count) (f:=fun i => (x i).level)
    (U:=fun i => ((x i).width:ℝ)+1) b (fun _ => by simp) 1
    (by intro i; simp only [Nat.cast_one,one_mul,overhead];gcongr <;> linarith)
    (a.fst.fst.paid x b) ((Fixed.num 0).paid x b) (paid_level _)

theorem paid_tops (x : ι → Grove) :
    Paid F x (fun i => (x i).tops) (fun i => (x i).overhead) := by
  have b := enough x
  have a := Fixed.var (F:=F) (X:=Grove × Mem ℕ)
  let X := Grove × Mem ℕ
  let z := fun i => (x i,(x i).levels)
  let n := fun i => (x i).count
  let U := fun i => ((x i).count:ℝ)+1
  have v := Fixed.var (F:=F) (X:=X × ℕ)
  have p := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have g := p.fst.fst.snd
  have u := p.fst.fst.fst.snd
  have f := ((g.get p.fst.snd).eq (g.get p.snd)).both
    ((u.snd.fst.get p.snd).get (u.fst.get p.fst.snd))
  refine (Paid.input.pair (paid_levels x)).seq ?_
  exact Paid.tabulate (n:=n) (f:=fun i => (x i).peak)
    (U:=U) b (fun _ => by simp [U]) 1
    (by intro i; simp only [n,U,Nat.cast_one,one_mul,overhead];gcongr <;> linarith)
    (a.fst.fst.fst.paid z b) ((Fixed.num 0).paid z b)
    (v.fst.fst.fst.fst.argmax f p.snd.asInt (fun i : Tick n => (z i.1,i.2.val))
     (fun _ => le_add_of_nonneg_left (by positivity))
     (fun _ => le_add_of_nonneg_right zero_le_one))

theorem paid_roots (x : ι → Grove) :
    Paid F x (fun i => (x i).roots) (fun i => (x i).overhead) := by
  have b := enough x
  have a := Fixed.var (F:=F) (X:=Grove × Mem ℕ)
  have y := Fixed.var (F:=F) (X:=(Grove × Mem ℕ) × ℕ)
  exact (Paid.input.pair (paid_tops x)).seq
    (a.fst.fst.fst.enumerate ((y.fst.snd.get y.snd).eq y.snd) _ b
      (fun _ => (le_add_of_nonneg_right zero_le_one).trans (floor _)))

end Grove
end NR53.Nested
