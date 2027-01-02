import NR15.Roll.Through

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scatter

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {n₀ q₀ k₀ H₀ N₀ M₀ : ι → ℕ} {g₀ : ι → Mem Bool}
  {f : ι → Replace.Packet F} {X : ι → Grid F}

variable {C : Fin n → Finset ℕ} {w : ℕ} {v : Fin n → F}


def Sound (n q w l : ℕ) (κ : Replace.Packet F) (Y : Grid F) : Prop :=
  ∃ (_ : NeZero n) (C : Fin n → Finset ℕ), Straight n κ ∧ Fence κ C w ∧ Covered C q Y ∧
    ∀ i : Fin n, (Root.Perch.stack κ i).card ≤ l

omit [NeZero n]
theorem Sound.total_fee (z : Sound n q w l κ Y) :
    ∑ j ∈ range κ.1, fee n q w κ (Height.pos true κ.1 j)
      ≤ κ.1*(n+q+1)+n*l*(w+1) := by
  obtain ⟨i,_,p,_,_,e⟩ := z
  exact total p e

theorem Sound.line_fee (z : Sound n q w l κ Y) (r : t < κ.1) :
    count (active q κ (Height.pos true κ.1 t) (stage n q κ Y t)) ≤ w := by
  obtain ⟨i,_,p,h,a,_⟩ := z
  exact h.width p (Height.pos_lt _ r) (h.stage_ok p a r.le)

variable {w₀ l₀ : ι → ℕ}

theorem paid_all (z : ∀ i, Sound (n₀ i) (q₀ i) (w₀ i) (l₀ i) (f i) (X i))
    (h : Budget S)
    (e : ∀ i, (((f i).1*(n₀ i+q₀ i+1) + n₀ i*l₀ i*(w₀ i+1) : ℕ) : ℝ) ≤ S i) :
    Paid F (fun i => ((n₀ i,q₀ i),f i,X i))
      (fun i => applyAll (n₀ i) (q₀ i) (f i) (X i)) S := by
  let A := fun i => ((n₀ i,q₀ i),f i,X i)
  let s := fun i => stage (n₀ i) (q₀ i) (f i) (X i)
  let d := fun i => (f i).1
  let o := fun i => Height.pos true (d i)
  let U := fun i j => (fee (n₀ i) (q₀ i) (w₀ i) (f i) (o i j) : ℝ)
  have b (i j) (_ : j < d i) : 1 ≤ U i j := by
    unfold U fee
    norm_cast
    omega
  refine Paid.amortized (a:=A) (n:=d) (s:=s) (U:=U) h b 1 ?_ Paid.input.snd.fst.fst
    Paid.input.snd.snd ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    unfold U o d
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr (z i).total_fee).trans (e i)
  let B := fun j : Tick d => ((A j.1,j.2.val),s j.1 j.2.val)
  let T := fun j : Tick d => U j.1 j.2.val
  have r : Budget T := fun j => b _ _ j.2.isLt
  have y := Paid.input (F:=F) (a:=B) (T:=T)
  have p : Fixed F (fun x : ℕ × ℕ => Height.pos true x.1 x.2) := by
    simp only [Height.pos,ite_true]
    circuit
  have w := y.fst.fst.snd.fst
  have k := (w.fst.pair y.fst.snd).seq (p.paid _ r)
  refine (y.fst.fst.fst.pair (w.pair (k.pair y.snd))).seq
    (paid_blast (ι:=Tick d) (f:=fun j => f j.1) (k₀:=fun j => o j.1 j.2.val)
      (X:=fun j => s j.1 j.2.val) (n₀:=fun j => n₀ j.1) (q₀:=fun j => q₀ j.1) r ?_ ?_ ?_)
  · intro i;unfold T U fee;norm_cast;omega
  · intro i;unfold T U fee;norm_cast;omega
  intro i
  unfold T U fee
  norm_cast
  exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ((z i.1).line_fee i.2.isLt))) (Nat.le_add_left ..)


end NR15.Scatter
