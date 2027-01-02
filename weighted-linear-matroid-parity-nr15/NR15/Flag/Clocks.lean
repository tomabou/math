import NR15.Flag.Contact

/-! Layer clocks and deposit pages with true-inner-dimension billing. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Contact
open NR53 Contacts Nested
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {δ : ℝ} {x : I → X} {z : I → Request F} {s b r c : I → ℕ}
  {q : I → Mask} {R C : I → Mem ℕ}

theorem fixed_bare : Fixed F (bare (F:=F)) := by
  have e := Fixed.var (F:=F) (X:=Request F)
  have h := e.snd.fst
  have w := h.times h
  have n := e.fst.fst.snd
  have l := ((w.atMost n).by_test n w).congr (fun _ => (max_def ..).symm)
  exact (e.snd.pair l).pair (e.fst.snd.snd.fst.pair e.fst.snd.fst.empty)

section
variable (a : 0 < δ) (v : ∀ i, Fit (z i) (s i))
  (hz : Paid F x z (fun i => cost δ (z i) (s i)))
include a v hz

theorem paid_clocks (hb : Paid F x b (fun i => cost δ (z i) (s i)))
    (hp : Paid F x r (fun i => cost δ (z i) (s i))) (l : ∀ i, r i ≤ col (z i))
    (hq : Paid F x q (fun i => cost δ (z i) (s i))) :
    Paid F x (fun i => Batch.request (b i) (r i) (row (z i)) (q i) (Batch.tags (z i).1))
      (fun i => cost δ (z i) (s i)) := by
  let Header := ℕ × ℕ × ℕ × Mask × Mem ℕ
  have u := Fixed.var (F:=F) (X:=Header)
  have w := Fixed.var (F:=F) (X:=(Header × ℕ) × ℕ)
  have y := w.fst.fst.snd.snd
  have m := ((y.snd.snd.get w.snd).eq w.fst.fst.fst).both
    ((y.snd.fst.get w.snd).get w.fst.snd)
  let T := fun i => 2*cost δ (z i) (s i)
  have p : Budget T := by intro i; unfold T; linarith [(v i).budget a.le]
  have d (i) : (r i:ℝ)*((row (z i):ℝ)+1) ≤ T i := by
    have u : (r i:ℝ) ≤ col (z i) := Nat.cast_le.mpr (l i)
    have e := (v i).area a.le
    have t := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (row (z i)))
    have w := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (col (z i)))
      (Nat.one_le_cast.mpr (v i).positive)
    unfold T
    linarith
  apply (hb.pair (hp.pair (hz.fst.fst.fst.pair (hq.pair hz.fst.snd.snd.snd.fst)))).seq
  exact (u.snd.fst.minTable u.snd.snd.fst (Fixed.left.seq u.snd.snd.fst)
    (m.branch w.snd y.fst) _ p d).grow 2 fun _ => by simp [T]


theorem paid_time (hb : Paid F x b (fun i => cost δ (z i) (s i))) :
    Paid F x (fun i => (Batch.row (z i).1 (b i),Batch.col (z i).1 (b i)))
      (fun i => cost δ (z i) (s i)) := by
  have k := hz.fst.snd.snd.snd.snd
  exact (paid_clocks a v hz hb hz.fst.fst.fst (fun i => (v i).narrow) k.fst).pair
    (paid_clocks a v hz hb hz.fst.fst.snd (fun _ => le_rfl) k.snd)

theorem paid_sample (hr : Paid F x R (fun i => cost δ (z i) (s i)))
    (hc : Paid F x C (fun i => cost δ (z i) (s i))) :
    Paid F x (fun i => Panel.Sample.run (bare (z i),R i,C i))
      (fun i => cost δ (z i) (s i)) := by
  have p := hz.thenFixed fixed_bare fun i => (v i).budget a.le
  exact (p.pair (hr.pair hc)).seq (Panel.Sample.paid_run a _ s fun i => (v i).plan)

theorem paid_layer (hb : Paid F x b (fun i => cost δ (z i) (s i))) :
    Paid F x (fun i => Batch.layer (z i).1 (b i)) (fun i => cost δ (z i) (s i)) := by
  have t : Budget (fun i => cost δ (z i) (s i)) := fun i => (v i).budget a.le
  have u := paid_time a v hz hb
  have w := hz.fst.fst.fst.thenFixed Fixed.var.empty t
  have g := paid_sample a v hz u.fst w
  have f := paid_sample a v hz w u.snd
  let A := (ℕ × ℕ) × (Mem ℕ × Mem ℕ) × Grid F × Grid F
  have y := Fixed.var (F:=F) (X:=A)
  have j := Fixed.var (F:=F) (X:=(A × ℕ) × ℕ)
  have d := j.fst.fst.snd
  have e := d.snd
  have r := (d.fst.snd.get j.snd).lt (d.fst.fst.get j.fst.snd)
  have cell := r.by_test ((e.fst.get j.fst.snd).get j.snd) ((e.snd.get j.fst.snd).get j.snd)
  have prep := hz.fst.fst.pair (u.pair (g.pair f))
  have read := prep.seq (Fixed.payRect y.fst.fst y.fst.snd cell _ t
    (fun i => box_le (v i).positive (v i).long le_rfl le_rfl ((v i).area a.le)))
  exact read.congr fun i => (v i).layer (b i)
end


theorem paid_page (a : 0 < δ) (x : I → Request F) (s : I → ℕ)
    (v : ∀ i, Fit (x i) (s i)) :
    Paid F x (fun i => Grove.page (x i).1) (fun i => price δ (x i) (s i)) := by
  let n := fun i => Batch.layers (x i).1
  let t := fun i => price δ (x i) (s i)
  let u := fun i => cost δ (x i) (s i)
  have l (i) : (n i:ℝ) ≤ t i :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) ((v i).budget a.le)
  have bt : Budget t := fun i => le_trans (by simp [n,Batch.layers]) (l i)
  have bu : Budget u := fun i => (v i).budget a.le
  have k := Fixed.var (F:=F) (X:=Request F)
  have q := (((Fixed.num 2).times k.fst.fst.snd).asInt.paid x bt).seq
    (paid_log F (fun i => 2*Batch.t (x i).1) bt (fun i => by
      refine le_trans ?_ (l i)
      simp [n,Batch.layers]))
  have m := q.thenFixed (Fixed.var.inc (.num 1)) bt
  have y := Paid.input (F:=F) (a:=fun j : Tick n => (x j.1,j.2.val))
    (T:=fun j => u j.1)
  have c := paid_time a (z:=fun j : Tick n => x j.1)
    (s:=fun j => s j.1) (fun j => v j.1) y.fst y.snd
  have d := paid_layer a (z:=fun j : Tick n => x j.1)
    (s:=fun j => s j.1) (fun j => v j.1) y.fst y.snd
  have h (i) : (n i:ℝ)*u i ≤ ((1:ℕ):ℝ)*t i := by
    rw [Nat.cast_one,one_mul]
    exact le_rfl
  have p : Paid F x (fun i => Grove.clocks (x i).1) t :=
    Paid.tabulate (n:=n) (f:=fun i j =>
      (Batch.row (x i).1 j,Batch.col (x i).1 j)) bt bu 1 h m
        (((Fixed.num 0).empty.pair (Fixed.num 0).empty).paid x bt) c
  have w : Paid F x (fun i => Batch.solve (x i).1) t :=
    Paid.tabulate (n:=n) (f:=fun i => Batch.layer (x i).1) bt bu 1 h m
      ((Fixed.lit 0).empty.empty.paid x bt) d
  exact Paid.input.fst.pair (p.pair (m.pair w))


end NR15.Flag.Contact
