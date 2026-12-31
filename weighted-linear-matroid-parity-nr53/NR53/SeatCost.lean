import NR53.SignedStart

/-! Pricing and reconstructing unit addresses needs one scan
of each list in the roster. -/
set_option autoImplicit false
namespace NR53.Ordinary
open Elim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {r : I → ℕ} {o : I → Roster} {u v : I → Mem ℤ}
  {s : I → State F} {T : I → ℝ}

abbrev PriceRows := Roster × Mem ℤ × Mem ℤ

theorem fixed_pivot : Fixed F (fun x : PriceRows × ℕ =>
    pivotCell x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have a := Fixed.var (F := F) (X := PriceRows × ℕ)
  have l := a.fst.fst
  have i := a.snd
  have z := i.quot (.num 2)
  have b := i.rem (.num 2)
  have p := l.fst.snd.get z
  have d := fixed_rows l
  have u := (Fixed.int 0).minus (a.fst.snd.snd.get (((Fixed.num 2).times p).inc b))
  have w := a.fst.snd.fst.get (l.snd.fst.snd.get (z.dec l.fst.fst))
  have h := l.snd.snd.snd.get ((i.dec d).quot (.num 2))
  have c := a.fst.snd.snd.get (((Fixed.num 2).times h).inc b)
  exact Fixed.by_test (i.lt ((Fixed.num 2).times l.fst.fst)) u
    (Fixed.by_test (i.lt d) (.by_test (b.eq (.num 1)) (.int 0) w) c)

theorem paid_prices (h : Budget T) (n : ∀ i, (count (o i):ℝ) ≤ T i) :
    Paid F (fun i => (o i,u i,v i)) (fun i => pivotCosts (o i) (u i) (v i)) T :=
  (fixed_count (Fixed.var (X := PriceRows)).fst).payTab (.int 0) fixed_pivot _ h n

theorem paid_slots (h : Budget T) (n : ∀ i, (r i:ℝ) ≤ T i) (b : ∀ i, (o i).2.1.1 ≤ r i) :
    Paid F (fun i => (r i,o i)) (fun i => slots (r i) (o i)) T := by
  let j := fun i => (r i,o i)
  have a := Fixed.var (F := F) (X := ℕ × Roster)
  have t := Fixed.var (F := F) (X := (ℕ × Roster) × ℕ)
  have l := Refine.paid_last a.snd.snd.fst.fst (t.fst.snd.snd.fst.snd.get t.snd)
    j h (fun i => (Nat.cast_le.mpr (b i)).trans (n i))
  have q := Fixed.var (F := F) (X := (ℕ × Roster) × Mem ℕ)
  have k := Fixed.var (F := F) (X := ((ℕ × Roster) × Mem ℕ) × ℕ)
  have w := k.fst.fst.snd.fst.fst.inc (k.fst.snd.get k.snd)
  exact (Paid.input.pair l).seq (q.fst.fst.payTab (.num 0) ((Fixed.num 2).times w) _ h n)

theorem paid_post {e : ℝ}
    (d : Dense F e (fun i => (s i).1.rows) (fun i => spanSize (s i).1))
    (b : ∀ i, Valid (s i)) :
    Paid F (fun i => (s i,u i,v i)) (fun i => post (s i) (u i) (v i))
      (bill e (fun i => (s i).1.rows) (fun i => spanSize (s i).1)) := by
  let a := fun i => roster (s i)
  let z := fun i => coords (s i).1 (a i)
  let T := bill e (fun i => (s i).1.rows) (fun i => spanSize (s i).1)
  have h := Paid.input (F := F) (T := T) (a := fun i => (s i,u i,v i))
  have p := h.fst.seq (paid_coords s d)
  have q (i) : area (a i) ≤ (9:ℕ)*T i := by
    rw [Nat.cast_ofNat]
    exact (area_bound _ (b i) (d.pos i)).trans
      (mul_le_mul_of_nonneg_left (wide_cover (d.pos i) d.gt.le) (by norm_num))
  have g : Budget (fun i => area (a i)) := fun i =>
    one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have k (i) : (count (a i):ℝ) ≤ area (a i) :=
    (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) (by simp))
  have t := p.seq ((paid_table a z).grow 9 q)
  have l := (p.fst.pair h.snd).seq ((paid_prices (o := a) (u := u) (v := v) g k).grow 9 q)
  have m (i) : (a i).2.1.1 ≤ (s i).1.rows := by
    obtain ⟨o⟩ := (b i).order
    exact (Nat.le_add_left _ _).trans_eq o.rows
  exact (t.pair l).pair ((h.fst.fst.fst.fst.pair p.fst).seq
    (paid_slots d.budget (fun i => (d.square i).1) m))

end NR53.Ordinary
