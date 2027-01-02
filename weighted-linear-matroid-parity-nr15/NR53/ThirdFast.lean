import NR53.ThirdOpen
import NR53.DuelCode
import NR53.ThirdWalk
import NR53.ThirdFees
import NR53.Dispatch

/-! Computing the two leg choices. Only a single scalar multiplication,
negation, and a guarded division are needed beyond the pivot search. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Third
open Buffered Elim

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

theorem fixed_value {C : X → Grid F} {i j : X → ℕ} {b : X → Bool}
    (l : Fixed F C) (u : Fixed F i) (v : Fixed F j) (t : Fixed F b) :
    Fixed F (fun k => value (C k) (i k) (j k) (b k)) :=
  (l.get u).get (((Fixed.num 2).times v).inc (t.branch (.num 1) (.num 0)))

theorem fixed_minus {a : X → F} (w : Fixed F a) : Fixed F (fun x => -a x) :=
  ((Fixed.lit 0).sub w).congr (by simp)

theorem fixed_split {C : X → Grid F} {r j i : X → ℕ}
    (m : Fixed F C) (h : Fixed F r) (q : Fixed F j) (u : Fixed F i) :
    Fixed F (fun k => splitAt (C k) (r k) (j k) (i k)) :=
  .by_test (u.lt h) ((Fixed.bit true).pair (fixed_minus
    ((fixed_value m u q (.bit true)).div (fixed_value m u q (.bit false)))))
    ((Fixed.bit false).pair (.lit 0))

theorem paid_split (r : I → ℕ) (s : I → Mem Bool) (Y : I → Grid F) (j : I → ℕ)
    (h : Budget T) (le : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => (r i,s i,Y i,j i)) (fun i => splitLeg (r i) (s i) (Y i) (j i)) T := by
  let A := ℕ × Mem Bool × Grid F × ℕ
  let x : I → A := fun i => (r i,s i,Y i,j i)
  have u := Fixed.var (F := F) (X := A × ℕ)
  have w := u.fst.snd.snd
  have v := (u.fst.snd.fst.get u.snd).both (fixed_value w.fst u.snd w.snd (.bit false)).isZero.neg
  have c := Duel.paid_seek Fixed.left v x h le
  exact (Paid.input.pair c).thenFixed (fixed_split w.fst u.fst.fst w.snd u.snd) h

theorem paid_legs (r p : I → ℕ) (s : I → Mem Bool) (Y : I → Grid F)
    (h : Budget T) (le : ∀ i, (p i:ℝ)*((r i:ℝ)+1) ≤ T i) :
    Paid F (fun i => (r i,p i,s i,Y i)) (fun i => legs (r i) (p i) (s i) (Y i)) T := by
  let a := fun i => (r i,p i,s i,Y i)
  let U := fun i => ((r i:ℝ)+1)
  have u : Budget U := by intro i;unfold U;simp
  apply Paid.tabulate (n := p) (f := fun i => splitLeg (r i) (s i) (Y i))
    h u 1 (by simpa using le) Paid.input.snd.fst
    (((Fixed.bit false).pair (.lit 0)).paid a h)
  have z := Paid.input (F := F) (a := fun i : Tick p => (a i.1,i.2.val))
    (T := fun i => U i.1)
  have w := z.fst.snd.snd
  exact (z.fst.fst.pair (w.fst.pair (w.snd.pair z.snd))).seq
    (paid_split _ _ _ _ (fun i => u i.1) (fun i => le_add_of_nonneg_right zero_le_one))

/-! The initial two panels are taken from the entry chart. The cost
includes the inverse singleton list and all zero padding. -/
def box (r p : ℕ) := ((r:ℝ)+1)*((p:ℝ)+1)

theorem box_le (r p : ℕ) : 1 ≤ box r p ∧ (r:ℝ) ≤ box r p ∧ (p:ℝ) ≤ box r p ∧
    (r:ℝ)*p ≤ box r p ∧ (p:ℝ)*(r+1:ℝ) ≤ box r p := by
  unfold box
  have hr := Nat.cast_nonneg (α := ℝ) r
  have hp := Nat.cast_nonneg (α := ℝ) p
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem paid_arrays (r p : I → ℕ) (a : I → Answer) (C Y : I → Grid F) :
    Paid F (fun i => (r i,p i,a i,C i,Y i)) (fun i => arrays (r i) (p i) (a i) (C i) (Y i))
      (fun i => box (r i) (p i)) := by
  let A := ℕ × ℕ × Answer × Grid F × Grid F
  let x : I → A := fun i => (r i,p i,a i,C i,Y i)
  let T := fun i => box (r i) (p i)
  have h : Budget T := fun i => (box_le _ _).1
  have le := fun i => (box_le (r i) (p i)).2
  have z := Paid.input (F := F) (a := x) (T := T)
  have m := (z.fst.pair (z.snd.fst.pair (z.snd.snd.fst.snd.pair z.snd.snd.snd.snd))).seq
    (paid_legs _ _ _ _ h (fun i => (le i).2.2.2))
  let B := A × Mem (Bool × F)
  have u := Fixed.var (F := F) (X := B)
  have w := Fixed.var (F := F) (X := (B × ℕ) × ℕ)
  have y := w.fst.fst.fst.snd.snd
  have q := w.fst.fst.snd.get w.snd
  have c := fixed_value y.snd.fst w.fst.snd w.snd q.fst
  have v := fixed_value y.snd.fst w.fst.snd w.snd q.fst.neg
  have d := fixed_minus (c.add (q.snd.mul v))
  have w' := ((y.fst.snd.get w.fst.snd).both (y.fst.fst.get w.snd).neg).branch
    (fixed_value y.snd.snd w.fst.snd w.snd q.fst.neg) (.lit 0)
  have size (i) : (r i:ℝ) ≤ T i ∧ (p i:ℝ) ≤ T i ∧ (r i:ℝ)*p i ≤ T i :=
    ⟨(le i).1,(le i).2.1,(le i).2.2.1⟩
  have l := (z.pair m).seq (u.fst.fst.payRect u.fst.snd.fst d _ h size)
  have k := (z.pair m).seq (u.fst.fst.payRect u.fst.snd.fst w' _ h size)
  exact (l.thenFixed (fixed_fresh Fixed.var) h).pair
    (k.thenFixed (fixed_fresh Fixed.var) h)

theorem paid_initial (x : I → Input F) (a : I → Answer) :
    Paid F (fun i => Route.entry (x i,a i)) (fun i => initial (x i) (a i))
      (fun i => box (x i).rows (x i).pairs) := by
  let r := fun i => (x i).rows
  let p := fun i => (x i).pairs
  let V := fun i => box (r i) (p i)
  have h : Budget V := fun i => (box_le _ _).1
  have z := Paid.input (F := F) (T := V) (a := fun i => Route.entry (x i,a i))
  have m := z.fst.fst.fst
  have y := (m.fst.pair (m.snd.pair z.snd)).seq
    (Greedy.paid_reset r p _ _ h (fun i => (box_le _ _).2.1))
  exact (m.fst.pair (m.snd.pair (z.fst.snd.pair (z.snd.snd.pair y.fst)))).seq
    (paid_arrays _ _ _ _ _)

/-! Initial cursor advances total at most the number of entries.
The canonical chart is supplied through the usual paid interface. -/
theorem paid_start (r p : I → ℕ) (a : I → Answer) (L H : I → Buffered.Panel F)
    (fresh : ∀ i, (H i).1 = 0) :
    Paid F (fun i => ((r i,p i),a i,L i,H i)) (fun i => start (r i) (p i) (a i) (L i) (H i))
      (fun i => box (r i) (p i)) := by
  let x := fun i => ((r i,p i),a i,L i,H i)
  let T := fun i => box (r i) (p i)
  have h : Budget T := fun i => (box_le _ _).1
  have z := Paid.input (F := F) (a := x) (T := T)
  have zero := (Fixed.num (F := F) 0).empty.paid x h
  have c := (z.snd.snd.snd.pair (z.fst.fst.pair (z.fst.snd.pair zero))).seq
    ((paid_heads H r p (fun _ _ => 0) (fun _ _ _ => Nat.zero_le _)).mono (U := T) (fun i => by
      unfold gapCost T box
      rw [fresh, Nat.cast_zero,zero_add,mul_one]
      have b := offset_bound (H i) (r i) (p i)
      linarith [offset_nonneg (p i) (fun _ => 0),Nat.cast_nonneg (α := ℝ) (r i)]))
  have d := Fixed.right.payTab (F := F) (.num 0) Fixed.right (fun i => (r i,p i))
    h (fun i => (box_le _ _).2.2.1)
  exact z.snd.snd.pair ((c.pair (z.fst.seq d)).pair
    (((Fixed.num 0).paid x h).pair z.snd.fst))

theorem paid_loaded (x : I → Input F) (a : I → Answer) :
    Paid F (fun i => Route.entry (x i,a i)) (fun i => loaded (x i) (a i))
      (fun i => box (x i).rows (x i).pairs) := by
  have z := Paid.input (F := F) (T := fun i => box (x i).rows (x i).pairs)
    (a := fun i => Route.entry (x i,a i))
  exact (z.fst.fst.fst.pair (z.fst.snd.pair (paid_initial x a))).seq
    (paid_start _ _ _ _ _ (fun _ => rfl))

end

/-! Size estimates for the whole sweep, including non-square inputs.
The inner product component contributes only b ordinary products. -/
section
variable {F : Type} [Field F] [DecidableEq F] {r p b t v : ℕ}
  {s : ℝ} {q : Memory F} {d : Duel.Decision}

theorem raw_le (a : Size r b) (hs : 2 ≤ s) :
    (r:ℝ)*((r:ℝ)+2*p) ≤ amount s r p := by
  simpa only [amount,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    wide_cover (n := r) (t := r+2*p) a.row hs

theorem enough (a : Size r b) (hs : 2 ≤ s) : 1 ≤ cost s r p b := by
  have l : (1:ℝ) ≤ b := by exact_mod_cast a.pos
  have w : (1:ℝ) ≤ r := by exact_mod_cast a.row
  exact one_le_mul_of_one_le_of_one_le l
    (le_trans (one_le_mul_of_one_le_of_one_le w
      (w.trans (le_add_of_nonneg_right (by positivity)))) (raw_le a hs))

theorem box_cost (a : Size r b) (hs : 2 ≤ s) :
    box r p ≤ 2 * cost s r p b := by
  have w : (1:ℝ) ≤ r := by exact_mod_cast a.row
  have l : (1:ℝ) ≤ b := by exact_mod_cast a.pos
  unfold box cost
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show amount s r p ≤ (b:ℝ) * amount s r p from le_mul_of_one_le_left
      (amount_pos _ _ _) l) (by norm_num : (0:ℝ) ≤ 2))
  nlinarith [raw_le (p := p) a hs,Nat.cast_nonneg (α := ℝ) p]

theorem bill_cost (a : Size r b) (hs : 2 ≤ s) :
    (r:ℝ)*bill r p b ≤ 6 * cost s r p b := by
  have w : (1:ℝ) ≤ r := by exact_mod_cast a.row
  have l : (1:ℝ) ≤ b := by exact_mod_cast a.pos
  have y : (r:ℝ)*((r:ℝ)+2*p+1) ≤ 2 * amount s r p := by
    nlinarith [raw_le (p := p) a hs,Nat.cast_nonneg (α := ℝ) p]
  rw [bill,← mul_assoc]
  exact (mul_le_mul y (show factor b ≤ 3*b by unfold factor;linarith)
    (zero_le_one.trans (factor_one b)) (by have := amount_pos s r p;positivity)).trans_eq
    (by unfold cost;ring)

omit [Field F] [DecidableEq F] in
theorem funds_le (s : ℝ) (g : Size r b) (p : ℕ) (q : Memory F) :
    funds s r p b q ≤ 2*(r:ℝ)*bill r p b + cost s r p b := by
  have w : (1:ℝ) ≤ r := by exact_mod_cast g.row
  have hp := Nat.cast_nonneg (α := ℝ) p
  have y : (0:ℝ) ≤ factor b := zero_le_one.trans (factor_one b)
  have u : unusedRows r p b (cursor q) ≤ (r:ℝ)*bill r p b := by
    rw [unusedRows,bill,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [offset_nonneg p (cursor q)]) y
  have v : ((Buffered.names p (colors q)).card:ℝ) * level r b ≤ (r:ℝ)*bill r p b := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (names_bound p (colors q))) (by unfold level;positivity))
    rw [level,bill,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) y
  have z : unflushed s r p b (number q) ≤ cost s r p b :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (amount_pos _ _ _)
  unfold funds; linarith

def credit (s : ℝ) (r p b n t : ℕ) (q : Memory F) :=
  funds s r p b q + 6*((n:ℝ)-t)*bill r p b

omit [Field F] [DecidableEq F] in
theorem initial_credit (g : Size r b) (hs : 2 ≤ s) (a : t ≤ r) :
    credit s r p b t 0 q ≤ (49:ℕ)*cost s r p b := by
  have y : (t:ℝ) ≤ r := Nat.cast_le.mpr a
  have l := mul_le_mul_of_nonneg_right y (zero_le_one.trans (bill_one r p b))
  unfold credit
  push_cast
  linarith [funds_le s g p q,bill_cost (p := p) g hs]

end

/-! Scalar implementation and pricing of the per-center query and
the two conditional panel commits, with a shared flag for both buffers. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

theorem bounded {r p b n : ℕ} (h : n ≤ 2*b) :
    (↑(r+2*p):ℝ) * ((n:ℝ)+1) ≤ bill r p b := by
  unfold bill factor
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · push_cast;linarith
  · exact add_le_add_left (by exact_mod_cast h) _

theorem paid_ask (r p b : I → ℕ) (q : I → Memory F) (t : I → ℕ)
    (g : ∀ i, Size (r i) (b i)) (u : ∀ i, Sized (r i) (p i) (b i) (q i))
    (le : ∀ i, bill (r i) (p i) (b i) ≤ T i) :
    Paid F (fun i => ((r i,p i),q i,t i)) (fun i => ask (r i) (p i) (q i) (t i)) T := by
  let A := (ℕ × ℕ) × Memory F × ℕ
  let x : I → A := fun i => ((r i,p i),q i,t i)
  have h : Budget T := fun i => (bill_one _ _ _).trans (le i)
  have l (i) : (p i:ℝ) * ((low (q i)).1+1:ℝ) ≤ T i := by
    have a := pending (g i) (u i)
    apply le_trans _ (le i)
    apply le_trans _ (bounded (n := (low (q i)).1) (by omega))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
  have z := Paid.input (F := F) (T := T) (a := x)
  have c := z.snd.fst
  have v := z.snd.snd.thenFixed ((Fixed.num 2).times Fixed.var) h
  have a := c.fst.fst
  have y := (a.pair (z.fst.snd.pair v)).seq (paid_row _ _ _ h l)
  have w := (a.pair (z.fst.snd.pair (v.thenFixed (Fixed.var.inc (.num 1)) h))).seq
    (paid_row _ _ _ h l)
  exact (z.fst.pair c.fst.snd).pair (c.snd.fst.pair (y.pair w))

theorem fixed_due {b n : X → ℕ} (h : Fixed F b) (q : Fixed F n) :
    Fixed F (fun i => due (b i) (n i)) := ((q.inc (.num 1)).rem h).eq (.num 0)

theorem paid_both (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (r p b : I → ℕ) (q : I → Memory F) (t : I → ℕ) (d : I → Duel.Decision)
    (g : ∀ i, Size (r i) (b i)) (u : ∀ i, Sized (r i) (p i) (b i) (q i))
    (le : ∀ i, bill (r i) (p i) (b i) ≤ T i)
    (charge : ∀ i, due (b i) (number (q i)) = true → amount s (r i) (p i) ≤ T i) :
    Paid F (fun i => ((r i,p i,b i),q i,t i,d i))
      (fun i => both (r i) (p i) (b i) (q i) (t i) (d i)) T := by
  have h : Budget T := fun i => (bill_one _ _ _).trans (le i)
  let a := fun i => ((r i,p i,b i),q i,t i,d i)
  let w := fun i => r i+2*p i
  have z := Paid.input (F := F) (T := T) (a := a)
  have m := z.fst
  have v := z.snd.fst
  have l := z.snd.snd.snd.snd.snd
  have f := (m.snd.snd.pair v.snd.snd.fst).thenFixed (fixed_due Fixed.left Fixed.right) h
  have A := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have y := m.fst.pair (m.thenFixed (A.fst.inc ((Fixed.num 2).times A.snd.fst)) h)
  have j := z.snd.snd.fst.thenFixed ((Fixed.num 2).times Fixed.var) h
  have k := j.pair (j.thenFixed (Fixed.var.inc (.num 1)) h)
  have dims (i) : r i ≤ w i := Nat.le_add_right _ _
  have cap (i) : (high (q i)).1+2 ≤ w i :=
    (pending (g i) (u i)).2.trans ((g i).twice.trans (dims i))
  have thin (i) : ((high (q i)).1+2:ℝ) ≤ 2 * Real.sqrt (r i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (g i).sqrt (show (0:ℝ) ≤ 2 by norm_num))
    exact_mod_cast (pending (g i) (u i)).2
  have eq := fun i => (pending (g i) (u i)).1
  have pay (i) : (w i:ℝ) * ((high (q i)).1+1:ℝ) ≤ T i :=
    (bounded (r := r i) (p := p i) (le_trans (Nat.le_add_right _ 2)
      (pending (g i) (u i)).2)).trans (le i)
  have first := ((v.fst.fst.pair (y.pair (k.pair l.fst))).pair f).seq
    (paid_commit P hs (fun i => low (q i)) r w _ _ _ _ _ h
      (fun i => (g i).row) dims (by intro i;rw [eq i];exact cap i)
      (by intro i;rw [eq i];exact thin i) (by intro i;rw [eq i];exact pay i) charge)
  have last := ((v.fst.snd.pair (y.pair (l.snd.pair l.fst))).pair f).seq
    (paid_commit P hs (fun i => high (q i)) r w _ _ _ _ _ h
      (fun i => (g i).row) dims cap thin pay charge)
  exact first.pair last

/-! Writing the new selections, refreshing every cursor, and any
pending matrix products are compiled on the successful branch only. -/
theorem fixed_write {a : X → Answer} {i j k x y : X → ℕ} (u : Fixed F a)
    (v : Fixed F i) (l : Fixed F j) (h : Fixed F k) (b : Fixed F x) (w : Fixed F y) :
    Fixed F (fun t => write (a t) (i t) (j t) (k t) (x t) (y t)) :=
  (((u.fst.put v (.bit false)).put h (.bit true)).put l (.bit true)).pair
    ((u.snd.put b (.bit false)).put w (.bit false))

theorem paid_accept (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (r p b : I → ℕ) (q : I → Memory F) (t v : I → ℕ) (d : I → Duel.Decision)
    (g : ∀ i, Size (r i) (b i)) (u : ∀ i, Sized (r i) (p i) (b i) (q i))
    (ok : ∀ i, Duel.Checks (ask (r i) (p i) (q i) (t i)) (d i))
    (yes : ∀ i, (d i).2.1 = true)
    (le : ∀ i, bill (r i) (p i) (b i) ≤ T i)
    (fee : ∀ i, extra s (r i) (p i) (b i) (q i) (t i) (d i) ≤ T i) :
    Paid F (fun i => (((r i,p i,b i),q i,t i,d i),v i))
      (fun i => accept (r i) (p i) (b i) (q i) (t i) (v i) (d i)) T := by
  let m := fun i => (both (r i) (p i) (b i) (q i) (t i) (d i)).2
  have f := fun i => (u i).ahead (d := d i) ((ok i).yes (yes i))
  have split (i) : gapCost (m i) (r i) (p i) (cursor (q i)) +
      (if due (b i) (number (q i)) then amount s (r i) (p i) else 0) ≤ T i := by
    have w := fee i
    rw [extra,ite_eq_left (yes i)] at w
    exact w
  have charge (i) (e : due (b i) (number (q i)) = true) :
      amount s (r i) (p i) ≤ T i := by
    have w := split i
    rw [ite_eq_left e] at w
    exact (le_add_of_nonneg_left (zero_le_one.trans (f i).budget)).trans w
  have cover (i) : gapCost (m i) (r i) (p i) (cursor (q i)) ≤ T i :=
    le_trans (le_add_of_nonneg_right
      (by split;exact amount_pos _ _ _;exact le_rfl)) (split i)
  let A := ((ℕ × ℕ × ℕ) × Memory F × ℕ × Duel.Decision) × ℕ
  let a : I → A := fun i => (((r i,p i,b i),q i,t i,d i),v i)
  have z := Paid.input (F := F) (T := T) (a := a)
  have w := z.fst.seq (paid_both P hs r p b q t d g u le charge)
  have y := z.fst.fst
  have c := (w.snd.pair (y.fst.pair (y.snd.fst.pair z.fst.snd.fst.snd.fst.fst))).seq
    ((paid_heads m r p _ f).mono cover)
  have h : Budget T := fun _ => (bill_one _ _ _).trans (le _)
  have l := Fixed.var (F := F) (X := A)
  have k := l.fst.snd.fst.snd.snd
  have D := l.fst.snd.snd.snd.snd.snd
  have x := fixed_write k.snd l.snd D.fst.fst D.fst.snd D.snd.fst D.snd.snd
  exact w.pair ((c.pair z.fst.snd.snd.snd.fst).pair
    (((k.fst.inc (.num 1)).pair x).paid a h))

theorem paid_judge (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (r p b : I → ℕ) (q : I → Memory F) (t v : I → ℕ) (d : I → Duel.Decision)
    (g : ∀ i, Size (r i) (b i)) (u : ∀ i, Sized (r i) (p i) (b i) (q i))
    (ok : ∀ i, Duel.Checks (ask (r i) (p i) (q i) (t i)) (d i))
    (le : ∀ i, bill (r i) (p i) (b i) ≤ T i)
    (fee : ∀ i, extra s (r i) (p i) (b i) (q i) (t i) (d i) ≤ T i) :
    Paid F (fun i => (((r i,p i,b i),q i,t i,d i),v i))
      (fun i => judge (r i) (p i) (b i) (q i) (t i) (v i) (d i)) T := by
  have h : Budget T := fun _ => (bill_one _ _ _).trans (le _)
  let a := fun i => (((r i,p i,b i),q i,t i,d i),v i)
  have z := Paid.input (F := F) (a := a) (T := T)
  have w := z.fst.snd.fst
  have m := z.fst.snd.snd.snd
  apply Paid.split (p := fun i => (d i).2.1) h m.snd.fst
  · let J := {i // (d i).2.1 = true}
    apply (paid_accept P hs (fun i : J => r i) (fun i => p i) (fun i => b i)
      (fun i => q i) (fun i => t i) (fun i => v i) (fun i => d i) (fun i => g i)
      (fun i => u i) (fun i => ok i) (fun i => i.property) (fun i => le i)
      (fun i => fee i)).congr
    intro i;rw [judge,ite_eq_left i.property]
  · let J := {i // (d i).2.1 ≠ true}
    have o := w.fst.pair ((w.snd.fst.fst.pair m.fst).pair w.snd.snd)
    apply (o.pull (fun i : J => i.val)).congr
    intro i;rw [judge,ite_eq_right i.property];rfl

/-! One step from raw arrays. A full block skips every subsequent
test. Every other step is charged the cost of the actual decision. -/
theorem paid_step (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (r p b : I → ℕ) (q : I → Memory F) (t v : I → ℕ)
    (g : ∀ i, Size (r i) (b i)) (u : ∀ i, Sized (r i) (p i) (b i) (q i)) :
    Paid F (fun i => ((r i,p i,b i),q i,t i,v i))
      (fun i => step (r i) (p i) (b i) (q i) (t i) (v i))
      (fun i => price s (r i) (p i) (b i) (q i) (t i)) := by
  let x := fun i => ((r i,p i,b i),q i,t i,v i)
  let T := fun i => price s (r i) (p i) (b i) (q i) (t i)
  have le := fun i => price_le s (u i) (t i)
  have h : Budget T := fun i => (bill_one _ _ _).trans (le i)
  have z := Paid.input (F := F) (a := x) (T := T)
  have f := z.fst
  have w := z.snd.fst
  have y := z.snd.snd
  have k := (w.snd.snd.fst.pair f.snd.snd).thenFixed
    (Fixed.left.lt (Fixed.right.times Fixed.right)) h
  apply Paid.test (p := fun i => number (q i) < b i ^2) h
    (k.congr (fun i => by rw [pow_two]))
  · let J := {i // number (q i) < b i^2}
    let a := fun i => ask (r i) (p i) (q i) (t i)
    let d := fun i => Duel.result (a i)
    have lo (i : J) : Duel.total (a i) ≤ T i ∧
        extra s (r i) (p i) (b i) (q i) (t i) (d i) ≤ T i := by
      have m := extra_nonneg s (u i) (Duel.answer ((u i).accurate (t i)))
      have n := Duel.total_le (a i)
      have c := bill_one (r i) (p i) (b i)
      have l : T i = bill (r i) (p i) (b i) + (Duel.total (a i) +
          extra s (r i) (p i) (b i) (q i) (t i) (d i)) := by
        simp only [T,price,i.property,↓reduceIte];rfl
      rw [l]
      change 0 ≤ extra s (r i) (p i) (b i) (q i) (t i) (d i) at m
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Duel.width (a i))]
    have arg := ((f.fst.pair f.snd.fst).pair (w.pair y.fst)).seq
      (paid_ask r p b q t g u le)
    have dec := (arg.pull (fun i : J => i.val)).seq
      ((Duel.paid (fun i : J => a i)).mono (fun i => (lo i).1))
    have source := z.pull (fun i : J => i.val)
    have s' := source.snd
    apply (((source.fst.pair (s'.fst.pair (s'.snd.fst.pair dec))).pair s'.snd.snd).seq
      (paid_judge P hs (fun i : J => r i) (fun i => p i) (fun i => b i)
        (fun i => q i) (fun i => t i) (fun i => v i) (fun i => d i)
        (fun i => g i) (fun i => u i) (fun i => Duel.answer ((u i).accurate _))
        (fun i => le i) (fun i => (lo i).2))).congr
    intro i; rw [step,ite_eq_left i.property]
  · let J := {i // ¬number (q i) < b i^2}
    apply (w.pull (fun i : J => i.val)).congr
    intro i;rw [step,ite_eq_right i.property]

/-! The same loop that determines the answer admits a bound of b
near-linear panel products including the initial allocation and scans. -/
theorem paid_run (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (x : I → Input F) (a : I → Answer) (b : I → ℕ)
    (ok : ∀ i, Valid (x i,a i)) (l : ∀ i, Len.Floor (x i,a i) 3)
    (g : ∀ i, Size (x i).rows (b i)) :
    Paid F (fun i => (Route.entry (x i,a i),b i)) (fun i => run (x i) (a i) (b i))
      (fun i => (b i:ℝ)*Greedy.rate s (x i)) := by
  let r := fun i => (x i).rows
  let p := fun i => (x i).pairs
  let n := fun i => (roster (x i,a i)).1.1
  let T := fun i => cost s (r i) (p i) (b i)
  let y := fun i => (Route.entry (x i,a i),b i)
  let q := fun i => sweep (x i) (a i) (b i)
  let U := fun i j => price s (r i) (p i) (b i) (q i j) j
  let W := fun i j => credit s (r i) (p i) (b i) (n i) j (q i j)
  have h : Budget T := fun i => enough (g i) hs
  have size (i j) (v : j ≤ n i) : Sized (r i) (p i) (b i) (q i j) := by
    obtain ⟨o⟩ := (ok i).order
    exact (safe (ok i) (l i) o (g i).pos v).sized
  have nle (i) : n i ≤ r i := by
    obtain ⟨o⟩ := (ok i).order
    have := o.rows
    dsimp only at this
    unfold n r
    omega
  have hu (i j) (v : j < n i) : 1 ≤ U i j :=
    (bill_one _ _ _).trans (price_le _ (size i j v.le) j)
  have spent (i j) (v : j < n i) : U i j + W i (j+1) ≤ W i j := by
    have e := pay_center s (g i) (size i j v.le) j ((roster (x i,a i)).1.2 j)
    have next : q i (j+1) =
        step (r i) (p i) (b i) (q i j) j ((roster (x i,a i)).1.2 j) := rfl
    unfold U W credit
    rw [next,Nat.cast_succ]
    linarith only [e]
  have end' (i) : 0 ≤ W i (n i) := by
    unfold W credit
    rw [sub_self,mul_zero,zero_mul,add_zero]
    exact funds_pos _ (g i) (size _ _ le_rfl)
  have init := (paid_loaded x a).grow 2 (U := T) (fun i => by
    rw [Nat.cast_ofNat]; exact box_cost (g i) hs)
  have z := Paid.input (F := F) (T := T) (a := y)
  have loop : Paid F y (fun i => q i (n i)) T := by
    apply Paid.credit (n := n) (s := q) (U := U) h hu W 49
      (fun i => initial_credit (g i) hs (nle i))
      end' spent z.fst.snd.fst.fst.fst (z.fst.seq init)
    let m := fun j : Tick n => ((y j.1,j.2.val),q j.1 j.2.val)
    have w := Paid.input (F := F) (a := m) (T := fun j => U j.1 j.2.val)
    have d := w.fst.fst
    have pair := d.fst.fst.fst.fst
    have id := (d.fst.snd.fst.fst.snd.pair w.fst.snd).thenFixed
      (Fixed.left.get Fixed.right) (fun j => hu j.1 _ j.2.isLt)
    have args := (pair.fst.pair (pair.snd.pair d.snd)).pair
      (w.snd.pair (w.fst.snd.pair id))
    exact args.seq (paid_step P hs (fun j : Tick n => r j.1) (fun j => p j.1)
      (fun j => b j.1) (fun j => q j.1 j.2.val) (fun j => j.2.val)
      (fun j => (roster (x j.1,a j.1)).1.2 j.2.val)
      (fun j => g j.1) (fun j => size j.1 _ j.2.isLt.le))
  exact loop.snd.snd

/-! The length-three branch of the short-block interface. The cost
bound is linear in the chosen block width although the number of
successful augmentations may be its square. -/
def block (a : State F) := run a.1 a.2 (Route.scale a 3)

theorem paid_block (P : ProductSpec F s Thin) (hs : 2 ≤ s)
    (a : I → State F) (w : ∀ i, Route.Short (a i) 3) :
    Paid F (fun i => Route.entry (a i)) (fun i => block (a i))
      (fun i => (Route.scale (a i) 3:ℝ)*Greedy.rate s (a i).1) := by
  let b := fun i => Route.scale (a i) 3
  let T := fun i => (b i:ℝ)*Greedy.rate s (a i).1
  have g (i) : Size (a i).1.rows (b i) :=
    ⟨(w i).many,(Nat.pow_le_pow_right (size_pos _ _) (by decide : 2 ≤ 3)).trans
      (dimensions (d := 3) (by decide) (w i).many).2.1⟩
  have h : Budget T := fun i => enough (g i) hs
  have l (i) : ((a i).1.rows:ℝ) ≤ T i := by
    have k := Greedy.rate_at_least (x := (a i).1) (w i).pos hs
    exact k.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans k)
      (by exact_mod_cast (g i).pos))
  have z := Paid.input (F := F) (T := T) (a := fun i => Route.entry (a i))
  have c := z.fst.fst.fst.fst.seq (paid_cubefloor F _ h l)
  have v := c.thenFixed (Route.fixed_size Fixed.var (.num 3)) h
  exact (z.pair v).seq (paid_run P hs (fun i => (a i).1) (fun i => (a i).2) b
    (fun i => (w i).valid) (fun i => (w i).low) g)

end

end NR53.Ordinary.Third
