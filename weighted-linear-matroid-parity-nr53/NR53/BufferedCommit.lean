import NR53.BufferedRead
import NR53.BoundaryPivot
import NR53.BranchesPaid

/-! Each double pivot reads the two numerical rows and columns
and writes two new outer products, including all divisions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}
variable [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

theorem fixed_coeff {u v : X → Mem F} {a b i j : X → ℕ} (p : Fixed F u)
    (q : Fixed F v) (c : Fixed F a) (d : Fixed F b) (e : Fixed F i) (g : Fixed F j) :
    Fixed F (fun z => coeff (u z) (v z) (a z) (b z) (i z) (j z)) :=
  (((p.get e).mul (q.get g)).sub ((p.get g).mul (q.get e))).div
    (((p.get c).mul (q.get d)).sub ((p.get d).mul (q.get c)))

theorem paid_correction (m : I → Panel F) (u v l g : I → Mem F)
    (r a b : I → ℕ) (h : Budget T) (le : ∀ t, (r t:ℝ) ≤ T t) :
    Paid F (fun i => (m i,(u i,v i),(l i,g i),r i,a i,b i))
      (fun i => correction (m i) (u i) (v i) (l i) (g i) (r i) (a i) (b i)) T := by
  let A := Panel F × (Mem F × Mem F) × (Mem F × Mem F) × ℕ × ℕ × ℕ
  let z : I → A := fun i => (m i,(u i,v i),(l i,g i),r i,a i,b i)
  have t := Fixed.var (F := F) (X := A)
  have y := Fixed.var (F := F) (X := A × ℕ)
  have c := y.fst.snd.snd.snd.snd
  have q := y.fst.snd.fst
  have U := t.snd.snd.snd.fst.payTab (.lit 0)
    (fixed_coeff q.fst q.snd c.fst c.snd y.snd c.snd) z h le
  have V := t.snd.snd.snd.fst.payTab (.lit 0)
    (fixed_coeff q.fst q.snd c.fst c.snd c.fst y.snd) z h le
  have w := Fixed.var (F := F) (X := A × Mem F × Mem F)
  exact (Paid.input.pair (U.pair V)).thenFixed
    (fixed_append (fixed_append w.fst.fst w.snd.fst w.fst.snd.snd.fst.fst)
      w.snd.snd w.fst.snd.snd.fst.snd) h

theorem paid_pivot (m : I → Panel F) (r w a b x y : I → ℕ) (h : Budget T)
    (sz : ∀ t, r t ≤ w t) (le : ∀ t, (w t:ℝ) * ((m t).1+1:ℝ) ≤ T t) :
    Paid F (fun i => (m i,(r i,w i),(a i,b i),x i,y i))
      (fun i => pivot (m i) (r i) (w i) (a i) (b i) (x i) (y i)) T := by
  have l (t) : (r t:ℝ) * ((m t).1+1:ℝ) ≤ T t :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sz t)) (by positivity)) (le t)
  have rle (t) : (r t:ℝ) ≤ T t :=
    le_trans (le_mul_of_one_le_right (by positivity) (by simp)) (l t)
  have z := Paid.input (F := F) (T := T) (a := fun i => (m i,(r i,w i),(a i,b i),x i,y i))
  have c := z.snd.fst
  have d := z.snd.snd.fst
  have e := z.snd.snd.snd
  have u := (z.fst.pair (c.fst.pair e.fst)).seq (paid_col m r x h l)
  have v := (z.fst.pair (c.fst.pair e.snd)).seq (paid_col m r y h l)
  have g := (z.fst.pair (c.snd.pair d.fst)).seq (paid_row m w a h le)
  have q := (z.fst.pair (c.snd.pair d.snd)).seq (paid_row m w b h le)
  exact (z.fst.pair ((u.pair v).pair ((g.pair q).pair (c.fst.pair d)))).seq
    (paid_correction m _ _ _ _ r a b h rle)

/-! A flush uses a rectangular product. The proof includes
transposition of the first list and the final elementwise subtraction. -/
section
open Elim

theorem paid_flush (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (m : I → Panel F) (r w : I → ℕ) (hr : ∀ t, 0 < r t)
    (sz : ∀ t, r t ≤ w t) (cap : ∀ t, (m t).1 ≤ w t)
    (thin : ∀ t, ((m t).1:ℝ) ≤ 2 * Real.sqrt (r t)) :
    Paid F (fun i => (m i,r i,w i)) (fun i => flush (m i) (r i) (w i))
      (fun i => wideTime s (r i) (w i)) := by
  let A := Panel F × ℕ × ℕ
  let x : I → A := fun i => (m i,r i,w i)
  let T := fun i => wideTime s (r i) (w i)
  have h : Budget T := wide_budget hr sz hs
  have box := fun i => wide_box (hr i) (sz i) hs
  have z := Fixed.var (F := F) (X := A)
  have t := Fixed.var (F := F) (X := (A × ℕ) × ℕ)
  have g := z.snd.fst.payRect z.fst.fst
    ((t.fst.fst.fst.snd.snd.fst.get t.snd).get t.fst.snd) x h (fun i =>
      ⟨(box i).1,(Nat.cast_le.mpr (cap i)).trans (box i).2.1,
       le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cap i))
        (Nat.cast_nonneg _)) (box i).2.2⟩)
  let job := fun i => transJob (m i) (r i)
  have input := Paid.input (F := F) (T := T) (a := x)
  have j : Paid F x job T :=
    (input.snd.fst.pair input.fst.fst).pair (g.pair input.fst.snd.snd.snd)
  have prod := P.narrow hs job w hr sz
  have out := (j.pair input.snd.snd).seq (prod.grow 3 (U := T) (by
    intro i
    change (1 + (m i).1 / Real.sqrt (r i)) * T i ≤ (↑(3:ℕ):ℝ) * T i
    have u : 0 < (r i:ℝ) := Nat.cast_pos.mpr (hr i)
    have := (div_le_iff₀ (Real.sqrt_pos.mpr u)).mpr (thin i)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (h.nonneg i)))
  have q := Fixed.var (F := F) (X := A × Grid F)
  have e := Fixed.var (F := F) (X := ((A × Grid F) × ℕ) × ℕ)
  have diff := ((e.fst.fst.fst.fst.snd.fst.get e.fst.snd).get e.snd).sub
    ((e.fst.fst.snd.get e.fst.snd).get e.snd)
  exact ((input.pair out).seq
    (q.fst.snd.fst.payRect q.fst.snd.snd diff _ h box)).thenFixed (fixed_fresh Fixed.var) h

end

/-! The product fee is conditional on the flush flag. Just advancing
the two lists does not buy a product at zero cost. -/
theorem paid_commit (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (m : I → Panel F) (r w a b x y : I → ℕ) (now : I → Bool) (h : Budget T)
    (hr : ∀ t, 0 < r t) (sz : ∀ t, r t ≤ w t)
    (cap : ∀ t, (m t).1+2 ≤ w t)
    (thin : ∀ t, ((m t).1+2:ℝ) ≤ 2 * Real.sqrt (r t))
    (le : ∀ t, (w t:ℝ) * ((m t).1+1:ℝ) ≤ T t)
    (fee : ∀ t, now t = true → wideTime s (r t) (w t) ≤ T t) :
    Paid F (fun i => ((m i,(r i,w i),(a i,b i),x i,y i),now i))
      (fun i => commit (m i) (r i) (w i) (a i) (b i) (x i) (y i) (now i)) T := by
  let v := fun i => ((m i,(r i,w i),(a i,b i),x i,y i),now i)
  let u := fun i => pivot (m i) (r i) (w i) (a i) (b i) (x i) (y i)
  have z := Paid.input (F := F) (T := T) (a := v)
  have e := z.fst.seq (paid_pivot m r w a b x y h sz le)
  apply Paid.split h (p := now) z.snd
  · let J := {i // now i = true}
    have g := paid_flush P hs (fun i : J => u i) (fun i => r i) (fun i => w i)
      (fun i => hr i) (fun i => sz i) (fun i => cap i)
      (fun i => by
        change ((↑((m i.val).1+2):ℝ)) ≤ _
        push_cast
        exact thin i)
    apply (((e.pair z.fst.snd.fst).pull (fun i : J => i.val)).seq
      (g.mono (fun i => fee i i.property))).congr
    intro i; simp only [commit,i.property,↓reduceIte];rfl
  · apply (e.pull (fun i : {i // now i ≠ true} => i.val)).congr
    intro i; simp [commit,i.property]

end NR53.Buffered
