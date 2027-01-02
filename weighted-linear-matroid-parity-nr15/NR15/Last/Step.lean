import NR15.Last.Output

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
variable {I : Type*} {β : Type} {a : I → Grid F} {b r : I → Stack} {g : I → ℕ} {fee : I → ℝ}

def cost (z : Stack) (u : ℕ) := wideTime (5/2) (2*(u+1)) (z.1+2*(u+1))

theorem room (z : Stack) (u : ℕ) : ((2*(u+1):ℕ):ℝ) ≤ cost z u :=
  (Elim.wide_box (by omega) (Nat.le_add_left _ z.1) (by norm_num : (2:ℝ) ≤ 5/2)).1

theorem one (z : Stack) (u : ℕ) : 1 ≤ cost z u :=
  le_trans (by exact_mod_cast (show 1 ≤ 2*(u+1) by omega)) (room z u)

theorem fits (z : Stack) (h : s.1 ≤ 2*u+1) : fee₁ s z ≤ cost z u := by
  apply (Elim.wide_mono (show s.1+1 ≤ 2*(u+1) by omega)
    (by norm_num : (2:ℝ) ≤ 5/2)).trans
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)

abbrev Round (F : Type) := (Request F × ℕ) × Answer

theorem fixed_bound {s : β → Stack} {u i : β → ℕ}
    (x : Fixed F s) (q : Fixed F u) (k : Fixed F i) :
    Fixed F (fun a => bound (s a) (u a) (i a)) :=
  fixed_lesser x.fst (k.times (q.inc (.num 1)))

theorem pay_splice (x : I → Round F) (h : Budget fee)
    (v : ∀ i, ((splice (x i).1.1.1.2.1 (x i).1.1.2 (x i).1.2 (x i).2).1:ℝ) ≤ fee i) :
    Paid F x (fun i => splice (x i).1.1.1.2.1 (x i).1.1.2 (x i).1.2 (x i).2) fee := by
  have w := Fixed.var (F:=F) (X:=Round F)
  have b := w.fst.fst.fst.snd.fst
  have l := fixed_bound b w.fst.fst.snd w.fst.snd
  have e := fixed_bound b w.fst.fst.snd (w.fst.snd.inc (.num 1))
  have n := w.snd.fst.fst.inc (e.dec l)
  have z := Fixed.var (F:=F) (X:=Round F × ℕ)
  have p := z.fst.snd.fst.fst
  have y := (z.fst.seq l).inc (z.snd.dec p)
  have a := (z.snd.lt p).by_test (z.fst.snd.fst.snd.get z.snd)
    ((z.fst.seq b).snd.get y)
  exact (n.paid x h).pair (n.payTab (.num 0) a x h v)

theorem pay_step (x : I → Round F) (v : ∀ i, (x i).2.1.1 ≤ (x i).1.1.2) :
    Paid F x (fun i => strip (x i).1.1.1.1
      (splice (x i).1.1.1.2.1 (x i).1.1.2 (x i).1.2 (x i).2)
      (x i).1.1.1.2.2 (x i).1.1.2) (fun i => cost (x i).1.1.1.2.2 (x i).1.1.2) := by
  have h : Budget (fun i => cost (x i).1.1.1.2.2 (x i).1.1.2) := fun _ => one _ _
  have u := Paid.input (F:=F) (a:=x) (T:=fun i => cost (x i).1.1.1.2.2 (x i).1.1.2) |>.fst.fst
  have y := pay_splice x h fun i =>
    (Nat.cast_le.mpr ((splice_size _ (v i) _).trans (by omega))).trans (room _ _)
  exact (((u.fst.fst.pair (y.pair u.fst.snd.snd))).pair u.snd).seq
    (pay_strip (a:=fun i => (x i).1.1.1.1) (r:=fun i => (x i).1.1.1.2.2) (g:=fun i => (x i).1.1.2) (b:=fun i => splice (x i).1.1.1.2.1 (x i).1.1.2 (x i).1.2 (x i).2) (fun i => fits _ (splice_size _ (v i) _))
      (fun i => (Nat.cast_le.mpr (by omega)).trans (room _ _)))


end NR15.Last
