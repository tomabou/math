import NR53.SparseKeysDigits

/-! The binary sort uses a scalar read, index division and remainder per digit. Each stable partition pays for both destination tables. -/
set_option autoImplicit false
noncomputable section
namespace NR53.SparseKeys
open Finset Heavy.Group
variable {n m i j k l r t : ℕ} {x : Series} {y : Packet}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section
variable {a : I → Series} {s : I → Frame}

theorem paid_start (a : I → Series) (b : Budget T)
    (u : ∀ i, ((a i).1:ℝ) ≤ T i) : Paid F a (fun i => start (a i)) T := by
  have v := Fixed.var (F:=F) (X:=Series)
  exact ((Fixed.num 1).paid a b).pair
    (v.fst.payTab (Fixed.num 0) Fixed.right a b u)

theorem paid_step (a : I → Series) (s : I → Frame) (b : Budget T)
    (u : ∀ i, ((a i).1:ℝ) ≤ T i) (h : ∀ i, (2:ℝ) ≤ T i) :
    Paid F (fun i => (a i,s i)) (fun i => step (a i) (s i)) T := by
  let X := fun i => (a i,s i)
  have z := Fixed.var (F:=F) (X:=Series × Frame)
  have k := Fixed.var (F:=F) (X:=(Series × Frame) × ℕ)
  have g := (((k.fst.fst.snd.get k.snd).quot k.fst.snd.fst).rem (.num 2))
  have w := z.fst.fst.payTab (.num 0) g X b u
  have f := ((z.fst.fst.pair (.num 1)).paid X b).pair ((z.snd.snd.paid X b).pair w)
  exact ((z.snd.fst.times (.num 2)).paid X b).pair
    (f.seq (paid_weave _ b u (fun i => by change (↑(1+1:ℕ):ℝ) ≤ T i;norm_num;exact h i)))

end

/-! Loop over exactly the computed number of binary digits, retaining the final inverse addresses. -/
def sortCost (m n : ℕ) := depth m * (n+2)

theorem cost_min (m n : ℕ) : n+2 ≤ sortCost m n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem paid_ranks (a : I → Packet) (h : ∀ i, (sortCost (a i).1 (a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => ranks (a i)) T := by
  let n := fun i => depth (a i).1
  let U := fun i => (↑((a i).2.1+2:ℕ):ℝ)
  have u (i) : ((a i).2.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (cost_min _ _))).trans (h i)
  have b : Budget T := fun i =>
    (Nat.one_le_cast.mpr (show 1 ≤ (a i).2.1+2 by omega)).trans
      ((Nat.cast_le.mpr (cost_min _ _)).trans (h i))
  have c : Budget U := fun _ => Nat.one_le_cast.mpr (by omega)
  have l (i) : (n i:ℝ) * U i ≤ (↑(1:ℕ):ℝ)*T i := by
    rw [Nat.cast_one,one_mul,← Nat.cast_mul];exact h i
  have v (i) : (logFactor (a i).1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ (show 0 < (a i).2.1+2 by omega)))).trans (h i)
  have q := ((Fixed.left.asInt.paid a b).seq (paid_log F _ b v)).thenFixed
    (Fixed.var.inc (.num 1)) b
  have d := (Paid.input (F:=F) (a:=a)).snd.seq (paid_start _ b u)
  let Z := fun i j => passes (a i).2 j
  suffices Paid F a (fun i => Z i (n i)) T from this.snd
  apply Paid.loop (n:=n) (s:=Z) b c 1 l q d
  let X := fun j : Tick n => ((a j.1,j.2.val),Z j.1 j.2.val)
  have p := Paid.input (F:=F) (a:=X) (T:=fun j => U j.1)
  exact (p.fst.fst.snd.pair p.snd).seq
    (paid_step _ _ (fun j => c j.1) (fun j => Nat.cast_le.mpr (Nat.le_add_right _ _))
      (fun j => by unfold U;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (a j.1).2.1]))

theorem paid_keys (x : I → ℕ × Mem ℕ × Mem ℕ) (b : Budget T)
    (u : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => keys (x i).1 (x i).2.1 (x i).2.2) T := by
  have z := Fixed.var (F:=F) (X:=ℕ × Mem ℕ × Mem ℕ)
  have c := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × Mem ℕ) × ℕ)
  have d := z.fst.bucket (c.fst.snd.fst.get c.snd) (.bit true) x b u
  exact (((z.fst.pair z.snd.snd).paid x b).fst.pair
    ((z.snd.snd.paid x b).pair d)).seq
    (z.fst.payTab (.num 0) (c.fst.snd.fst.get ((c.fst.snd.snd.get c.snd).dec (.num 1))) _ b u)

end NR53.SparseKeys
