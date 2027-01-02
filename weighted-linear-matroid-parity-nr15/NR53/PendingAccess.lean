import NR53.PendingSides

/-! Costs of the two list probes and selection of one forest for the new pair of vectors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}

section
variable {D : X → Half F} {row col len : X → ℕ} {o : X → Bool}
  {mask : X → Mem Bool} {left right : X → Mem F}

theorem sum_paid (q : Fixed F D) (a : Fixed F row) (b : Fixed F col)
    (t : I → X) (h : Budget T) (n w : I → ℕ)
    (e : ∀ i, Sound (n i) (D (t i))) (l : ∀ i, Light (n i) (w i) (D (t i)))
    (v : ∀ i, row (t i) < n i) (g : ∀ i, (w i:ℝ) ≤ T i) :
    Paid F t (fun i => sumAt (D (t i)) (row (t i)) (col (t i))) T := by
  have u := query_paid q.fst a b t h (fun i =>
    (Nat.cast_le.mpr ((e i).1.read_length (l i).1 (v i))).trans (g i))
  have r := query_paid q.snd a b t h (fun i =>
    (Nat.cast_le.mpr ((e i).2.read_length (l i).2 (v i))).trans (g i))
  exact (u.pair r).thenFixed (Fixed.left.add Fixed.right) h

theorem extend_paid (l : Fixed F len) (q : Fixed F D) (c : Fixed F o)
    (r : Fixed F mask) (a : Fixed F left) (b : Fixed F right)
    (t : I → X) (h : Budget T) (e : ∀ i, (len (t i):ℝ) ≤ T i) :
    Paid F t (fun i => extend (len (t i)) (D (t i)) (o (t i))
      (mask (t i)) (left (t i)) (right (t i))) T := by
  have v := grow_paid l (c.branch q.fst q.snd) r a b t h e
  have k := Fixed.var (F:=F) (X:=X × Piece F)
  exact (Paid.input.pair v).thenFixed ((k.fst.seq c).branch
    (k.snd.pair (k.fst.seq q.snd)) ((k.fst.seq q.fst).pair k.snd)) h

end

/-! The cost of an access or a compensated scalar assignment is bounded by a constant times the maximum list length plus one. No cross-product of the two lists is formed. -/
section
variable {z : X → Board F} {row col : X → ℕ} {v₀ : X → F}
  {a : I → X} {n₀ p₀ w₀ : I → ℕ}

structure Access (n p w : ℕ) (z : Board F) (i j : ℕ) : Prop where
  good : Valid n p z
  short : Short n p w z
  row : i < n
  col : j < p

theorem fixed_start {B : X → Grid F} (q : Fixed F B) :
    Fixed F (fun i => start (B i)) := q.pair (fixed_clean.pair fixed_clean)

theorem waiting_paid (q : Fixed F z) (r : Fixed F row) (s : Fixed F col)
    (h : Budget T) (e : ∀ i, Access (n₀ i) (p₀ i) (w₀ i)
      (z (a i)) (row (a i)) (col (a i))) (v : ∀ i, (w₀ i:ℝ) ≤ T i) :
    Paid F a (fun i => waiting (z (a i)) (row (a i)) (col (a i))) T := by
  have x := sum_paid q.snd.fst r s a h n₀ w₀
    (fun i => (e i).good.1) (fun i => (e i).short.1) (fun i => (e i).row) v
  have y := sum_paid q.snd.snd s r a h p₀ w₀
    (fun i => (e i).good.2) (fun i => (e i).short.2) (fun i => (e i).col) v
  exact (x.pair y).thenFixed (Fixed.left.add Fixed.right) h

theorem read_paid (q : Fixed F z) (r : Fixed F row) (s : Fixed F col)
    (h : Budget T) (e : ∀ i, Access (n₀ i) (p₀ i) (w₀ i)
      (z (a i)) (row (a i)) (col (a i))) (v : ∀ i, (w₀ i:ℝ) ≤ T i) :
    Paid F a (fun i => read (z (a i)) (row (a i)) (col (a i))) T :=
  ((((q.fst.get r).get s).paid a h).pair (waiting_paid q r s h e v)).thenFixed
    (Fixed.left.add Fixed.right) h

theorem assign_paid (q : Fixed F z) (r : Fixed F row) (s : Fixed F col)
    (l : Fixed F v₀) (h : Budget T) (e : ∀ i, Access (n₀ i) (p₀ i) (w₀ i)
      (z (a i)) (row (a i)) (col (a i))) (v : ∀ i, (w₀ i:ℝ) ≤ T i) :
    Paid F a (fun i => assign (z (a i)) (row (a i)) (col (a i)) (v₀ (a i))) T := by
  have b := waiting_paid q r s h e v
  have f := Fixed.var (F:=F) (X:=X × F)
  have d := f.fst.seq q
  have i := f.fst.seq r
  have c := (f.fst.seq l).sub f.snd
  exact (Paid.input.pair b).thenFixed
    ((d.fst.put i ((d.fst.get i).put (f.fst.seq s) c)).pair d.snd) h

end

end NR53.Windows.Pending
