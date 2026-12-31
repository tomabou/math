import NR53.ShrinkData

/-! Costed selection of the row prefix, physical cells, and the full leaf fee vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}
variable {ι : Type*} {T : ι → ℝ} {σ : ℝ} {v : ι → Shrink F}
namespace Shrink

def cost (x : Shrink F) := ((x.rows:ℝ)+x.count+1)*(x.width+1:ℝ)

theorem sizes (x : Shrink F) : 1 ≤ cost x ∧ (x.rows:ℝ) ≤ cost x ∧ (x.count:ℝ) ≤ cost x ∧
    (x.width:ℝ)+1 ≤ cost x ∧ (x.rows:ℝ)*x.width ≤ cost x ∧ (x.count:ℝ)*(x.width+1) ≤ cost x := by
  have a : (x.width:ℝ)+1 ≤ cost x := le_mul_of_one_le_left (by positivity) (by simp; positivity)
  have b : (x.rows:ℝ)+x.count+1 ≤ cost x := le_mul_of_one_le_right (by positivity) (by simp)
  refine ⟨le_trans (by simp) a,by linarith,by linarith,a,?_,?_⟩
  · unfold cost;gcongr ?_ * ?_ <;> linarith
  unfold cost
  gcongr ?_ * _
  linarith

theorem budget (v : ι → Shrink F) : Budget (cost ∘ v) := fun _ => (sizes _).1

theorem pay_table (v : ι → Shrink F) :
    Paid F v (fun i => (v i).table) (cost ∘ v) := by
  have b := budget v
  have s := Fixed.var (F:=F) (X:=Shrink F)
  have a := Fixed.var (F:=F) (X:=Shrink F × ℕ)
  have z := Fixed.var (F:=F) (X:=(Shrink F × ℕ) × ℕ)
  have q := z.fst.fst.fst.snd.fst
  have y := (z.fst.fst.snd.fst.fst.snd.snd.get (q.get z.fst.snd)).get (q.get z.snd)
  have u := s.fst.fst.fst
  have w (i) : ((v i).width:ℝ) ≤ cost (v i) :=
    (le_add_of_nonneg_right zero_le_one).trans (sizes _).2.2.2.1
  have d := s.fst.fst.snd.payRect u y v b (fun i =>
    ⟨(sizes _).2.1,w i,(sizes _).2.2.2.2.1⟩)
  have e := u.payTab (.bit false) (a.snd.lt a.fst.fst.fst.snd) v b w
  have f := u.payTab (.int 0) (a.fst.snd.fst.snd.get (a.fst.fst.snd.fst.get a.snd)) v b w
  exact ((u.paid v b).pair (e.pair d)).pair f

/-! Charge the mask, pin address, numerical column, and price reads for each retained record. -/
theorem pay_note (z : ι → Shrink F × ℕ) :
    Paid F z (fun i => (z i).1.note (z i).2) (fun i => ((z i).1.width:ℝ)+1) := by
  have b : Budget (fun i => ((z i).1.width:ℝ)+1) := fun _ => by simp
  have a := Fixed.var (F:=F) (X:=Shrink F × ℕ)
  have t := a.fst.snd.snd.snd.fst.snd.get a.snd
  have c := Fixed.var (F:=F) (X:=(Shrink F × ℕ) × ℕ)
  have q := c.fst.seq t
  have v := q.snd.snd.snd.snd.get (c.fst.fst.fst.snd.fst.get c.snd)
  have w := a.fst.fst.fst.fst.payTab (.bit false) v z b
    (fun _ => le_add_of_nonneg_right zero_le_one)
  have f := a.fst.fst.snd.snd.get t.fst
  exact (f.paid z b).pair (((Fixed.int 0).empty.paid z b).pair
    ((t.snd.snd.fst.paid z b).pair ((t.snd.snd.snd.fst.paid z b).pair w)))

theorem pay_archive (v : ι → Shrink F) :
    Paid F v (fun i => (v i).archive) (cost ∘ v) := by
  have b := budget v
  have x := Fixed.var (F:=F) (X:=Shrink F)
  have t := Fixed.var (F:=F) (X:=(Shrink F × ℕ) × ℕ)
  have w := t.fst.fst
  have u := (w.snd.snd.snd.snd.get t.fst.snd).get (w.fst.snd.fst.get t.snd)
  have y := x.snd.snd.fst
  have z := x.fst.fst.fst
  have d := y.payRect z u v b (fun i => by
    have h := (sizes (v i)).2.2
    exact ⟨h.1,(le_add_of_nonneg_right zero_le_one).trans h.2.1,
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans h.2.2.2⟩)
  have c := ((Fixed.num 0).pair ((Fixed.int 0).empty.pair ((Fixed.int 0).pair
    ((Fixed.int 0).pair (Fixed.bit false).empty)))).paid (F:=F) v b
  refine (y.paid v b).pair (((z.paid v b).pair ?_).pair d)
  exact Paid.tabulate (n:=fun i => (v i).count) (f:=fun i => (v i).note)
    (U:=fun i => ((v i).width:ℝ)+1) b (fun _ => by simp) 1
    (fun _ => by rw [Nat.cast_one,one_mul]; exact (sizes _).2.2.2.2.2)
    (y.paid v b) c (pay_note _)

/-! A single run prepares the compacted packet and all contact rows with one postorder program. -/
abbrev Bundle (F : Type) := (ℕ × Tableau F × Replace.Packet F) × Mem (Grid F)
def bundle (x : Shrink F) : Bundle F := ((x.rows,x.cropped),x.order.result)

theorem pay_order (v : ι → Shrink F) :
    Paid F v (fun i => (v i).order) (cost ∘ v) := by
  have b := budget v
  have x := Fixed.var (F:=F) (X:=Shrink F)
  have y := Fixed.var (F:=F) (X:=Shrink F × ℕ)
  have a := x.fst.fst.fst.payTab (.num 0) y.snd v b (fun _ =>
    (le_add_of_nonneg_right zero_le_one).trans (sizes _).2.2.2.1)
  have t := pay_table v
  exact ((pay_archive v).pair (t.snd.pair t.fst.snd)).pair
    ((x.fst.fst.snd.paid v b).pair (a.pair a))

end Shrink

end NR53.Branched
