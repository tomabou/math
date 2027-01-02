import NR15.Flag.GlassRow


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

namespace Form
variable {z : Form F}

def charge (z : Form F) := Merge.price (z.width+z.tape.1)
def fee (z : Form F) := ((z.rows:ℝ)+1)*z.charge

theorem paid_row (a : ι → Form F × ℕ)
    (h : ∀ i, (a i).1.charge ≤ T i) :
    Paid F a (fun i => (a i).1.row (a i).2) T := by
  have v : Budget T := fun i => (Merge.floor _).trans (h i)
  let X := Form F × ℕ
  let Y := X × Ids
  have u := Fixed.enumerate
    (show Fixed F (fun x : X => x.1.tape.1) by circuit)
    (show Fixed F (fun x : X × ℕ => has x.1.1.tape x.1.2 x.2) by circuit)
    a v (fun i => (Nat.cast_le.mpr (Nat.le_add_left _ (a i).1.width)).trans
      ((Merge.base _).trans (h i)))
  let r := fun i => (a i,list (a i).1.tape (a i).2)
  have p : Paid F a r T := Paid.input.pair u
  let K := fun i => logFactor (a i).1.tape.1
  have e := paySearch
    (show Fixed F (fun x : Y => x.1.1.width) by circuit)
    (show Fixed F (fun _ : Y => (0:ℤ)) by circuit)
    (show Fixed F (fun x : Y × ℕ => x.1.2.1) by circuit)
    (show Fixed F (fun x : (Y × ℕ) × ℕ => reaches x.1.1.1.1.tape x.1.1.2 x.1.2 x.2) by circuit)
    (show Fixed F (fun x : (Y × ℕ) × ℕ =>
      gain x.1.1.1.1 x.1.1.2 x.1.1.1.2 x.1.2 x.2) by
      let j := Fixed.var (F:=F) (X:=(Y × ℕ) × ℕ)
      have q := j.fst.fst.fst.fst.snd.snd.fst
      exact ((j.fst.snd.lt j.fst.fst.fst.fst.fst.snd).either
        ((q.get j.fst.fst.fst.snd).eq (q.get j.fst.snd))).branch (.int (-1))
        (show Fixed F (fun x : (Y × ℕ) × ℕ =>
          endpoint x.1.1.1.1.tape x.1.1.2 x.2) by circuit).asInt)
    (a:=r) v (U:=fun i => (K i:ℝ)) (fun _ => Nat.one_le_cast.mpr (logFactor_pos _))
    (fun i => (price_buy (a:=(a i).1.width) (n:=(a i).1.width+(a i).1.tape.1)
      (by omega) (Nat.le_add_left _ _)).trans (h i))
    (fun _ _ _ => Nat.cast_le.mpr (logFactor_mono listed.bound))
  have q : Fixed F (fun x : X × Mem ℤ =>
      ((x.1.1.width,x.2),x.1.1.tape.1,x.1.1.cross x.1.2)) := by circuit
  exact ((Paid.input.pair (p.seq e)).thenFixed q v).seq (paid_expose _ h)

theorem paid_memoir (a : ι → Form F) :
    Paid F a (fun i => (a i).memoir) (fun i => (a i).fee) := by
  have u : Budget (fun i => (a i).charge) := fun _ => Merge.floor _
  have t : Budget (fun i => (a i).fee) :=
    fun i => one_le_mul_of_one_le_of_one_le (by simp) (u i)
  refine Paid.tabulate (n:=fun i => (a i).rows) (f:=fun i => (a i).row) t u 1
    (fun i => ?_) (Fixed.var.fst.snd.paid _ t) ((Fixed.lit 0).empty.empty.paid _ t)
    (paid_row _ (fun _ => le_rfl))
  rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg _)

theorem paid_blocks (a : ι → Form F) :
    Paid F a (fun i => (a i).blocks) (fun i => (a i).fee) := by
  let b := fun i => (a i,(a i).memoir)
  have t : Budget (fun i => (a i).fee) :=
    fun i => one_le_mul_of_one_le_of_one_le (by simp) (Merge.floor _)
  have u : Budget (fun i => ((a i).rows:ℝ)+1) := fun _ => by simp
  let N := fun i => (a i).tape.1 + 1
  let X := Form F × Mem (Rows F)
  have c : Fixed F (fun x : X => x.1.tape.1+1) := by circuit
  refine (Paid.input.pair (paid_memoir a)).seq (Paid.tabulate (n:=N)
    (f:=fun i j => tab (fun _ => 0) (a i).rows (fun k => (b i).2 k j))
    t u 1 ?_ (c.paid _ t) ((Fixed.lit 0).empty.empty.paid _ t) ?_)
  · intro i
    rw [Nat.cast_one,one_mul,fee,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (u.nonneg i)
    exact le_trans (Nat.cast_le.mpr (show N i ≤ (a i).width+(a i).tape.1+2 by unfold N; omega))
      (le_mul_of_one_le_right (by positivity) (by simp))
  let p := fun y : Tick N => (b y.1,y.2.val)
  exact Fixed.payTab (show Fixed F (fun x : X × ℕ => x.1.1.rows) by circuit)
    (Fixed.lit 0).empty
    (show Fixed F (fun x : (X × ℕ) × ℕ => x.1.1.2 x.2 x.1.2) by circuit)
    p (fun y => u _) (fun _ => le_add_of_nonneg_right zero_le_one)

end Form
end NR15.Flag.Glass
