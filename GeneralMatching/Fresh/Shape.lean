import GeneralMatching.Schedule

/-!
# 乱数表の寸法

辺リストの長さは一度の走査で数える。行数には整数平方根を使い、
語長には 1 から倍々に増やして求めた二進対数の切り上げを使う。
-/
namespace GM.Fresh
open WM WM.Machine WM.Machine.Code
noncomputable section

def shape (i : GM.Input) : ℕ × ℕ × ℕ :=
  (Phase.limit i.1 + 1, 2*i.1+i.2.length, 40*(12+Nat.clog 2 (i.2.length + i.1 + 2)))

def double (n : ℕ) (x : ℕ × ℕ) :=
  if decide (n ≤ x.2) then x else (x.1+1,x.2*2)

theorem double_spec (n i : ℕ) :
    (double n)^[i] (0,1) = (min i (Nat.clog 2 n),2^min i (Nat.clog 2 n)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [double,decide_eq_true_eq,← Nat.clog_le_iff_le_pow (b:=2) (by decide)]
    split
    · rw [show min (i+1) (Nat.clog 2 n) = min i (Nat.clog 2 n) by omega]
    · rw [show min (i+1) (Nat.clog 2 n) = min i (Nat.clog 2 n)+1 by omega,pow_succ]

namespace P

def ceiling : Code ℝ (Nat.clog 2) :=
  (times (n := fun n : ℕ => n) (z := fun _ => (0,1))
    (f := fun x => double x.1 x.2) arg ((atom .zeroI).pair (atom .oneI))
    (branch (arg.fst.binary arg.snd.snd .leI) arg.snd
      ((arg.snd.fst.binary (atom .oneI) .plusI).pair
        (arg.snd.snd.binary (nat 2) .mulI)))).fst.castFun (by
    intro n
    change ((double n)^[n] (0,1)).1 = _
    have h : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
    rw [double_spec,min_eq_right h])

theorem ceiling_time (n : ℕ) : ceiling.time n ≤ 70*n+20 := by
  rw [ceiling,time_castFun,fst,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ 63 ?_) _) _)
  · scalar_time; omega
  · intro x; scalar_time; rw [nat_time]; split <;> omega

def sizes : Code ℝ (fun i : ℕ × ℕ =>
    (Phase.limit i.1 + 1, 2*i.1+i.2, 40*(12+Nat.clog 2 (i.2+i.1+2)))) :=
  let scale := (nat 67).binary (nat 16) .mulI
  let height := (arg.fst.seq sqrt).binary (atom .oneI) .plusI
  let rows := ((scale.binary arg.fst .mulI).binary height .divI).binary (atom .oneI) .plusI
  let slots := ((nat 2).binary arg.fst .mulI).binary arg.snd .plusI
  let total := (arg.snd.binary arg.fst .plusI).binary (nat 2) .plusI
  rows.pair (slots.pair ((nat 40).binary ((nat 12).binary (total.seq ceiling) .plusI) .mulI))

theorem sizes_time (i : ℕ × ℕ) : sizes.time i ≤ 150*(i.1+i.2)+1000 := by
  have := sqrt_time (W:=ℝ) i.1
  have := ceiling_time (i.2+i.1+2)
  unfold sizes
  scalar_time
  simp only [nat_time]
  omega

def shape : Code ℝ Fresh.shape := (arg.fst.pair arg.snd.len).seq sizes

theorem shape_time (i : GM.Input) : shape.time i ≤ 20000*(i.1+i.2.length+2) := by
  have := sizes_time (i.1,i.2.length)
  have hs := len_le (W:=ℝ) arg.snd i
  simp only [arg,snd,time_seq,time_atom,Op.steps] at hs
  unfold shape
  scalar_time
  omega

end P
end
end GM.Fresh
