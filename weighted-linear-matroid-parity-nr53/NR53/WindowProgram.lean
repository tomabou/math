import NR53.WindowLayout
import NR53.WindowLists
import NR53.Narrow
import NR53.WindowCount
import NR53.SumTab

/-! One rectangular multiplication in a window of s squared rows. The final rows of the last window need not all be occupied. Both factors share the extracted list of active update identifiers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {δ : ℝ}

abbrev Batch (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Mem (Mem Bool) × Grid F × Grid F
abbrev SectionAt (F : Type) := (Batch F × Order) × ℕ

def rows (x : Batch F) := x.1.1.1
def cols (x : Batch F) := x.1.1.2
def step (x : Batch F) := x.1.2.1
def rank (x : Batch F) := x.1.2.2
def height (x : Batch F) := step x * step x
def count (x : Batch F) := rows x / height x + 1
def arrange (x : Batch F) := layout (rows x) (rank x) x.2.1
def live (x : Batch F) (a : Order) (l : ℕ) := active (rows x) (height x) (rank x) a x.2.1 l

def first (x : Batch F) (a : Order) (l : ℕ) (d : Ids) :=
  rectangle (height x) d.1 (fun i j => x.2.2.1 (a.2 (height x*l+i)) (d.2 j))

def second (x : Batch F) (d : Ids) :=
  rectangle d.1 (cols x) (fun i j => x.2.2.2 (d.2 i) j)

def block (x : Batch F) (a : Order) (l : ℕ) (d : Ids) : Job F :=
  ((height x,d.1),first x a l d,second x d)

def single (x : Batch F) (a : Order) (l : ℕ) :=
  wide (block x a l (live x a l)) (cols x)

def layers (x : Batch F) (a : Order) :=
  tab (fun _ _ => 0) (count x) (single x a)

def collect (x : Batch F) (a : Order) (f : Mem (Grid F)) :=
  rectangle (rows x) (cols x) (fun i j =>
    f (a.1 i / height x) (a.1 i % height x) j)

def run (x : Batch F) :=
  let a := arrange x
  collect x a (layers x a)

structure Sized (x : Batch F) : Prop where
  pos : 0 < step x
  room : height x ≤ rows x
  tall : height x ≤ cols x
  thin : rank x ≤ cols x

structure Covers (x : Batch F) : Prop where
  support : ∀ i < rows x, ∀ j < rank x, x.2.2.1 i j ≠ 0 → x.2.1 j i = true
  family : NestedRows (rows x) (rank x) x.2.1

theorem Sized.positive {x : Batch F} (a : Sized x) : 0 < height x :=
  Nat.mul_pos a.pos a.pos

/-! Charge the scan of k masks over all h positions in a window. Costs include deciding whether to append each identifier to the active list. -/
section
variable {x : Batch F} {a : Order}

def tally (x : Batch F) (a : Order) (l : ℕ) :=
  tab 0 (rank x) (fun i => totalN (height x)
    (fun j => if bit (rows x) (height x) a (x.2.1 i) l j then 1 else 0))

theorem tally_live (x : Batch F) (a : Order) (l : ℕ) :
    enumerate (fun i => decide (0 < tally x a l i)) (rank x) = live x a l := by
  suffices ∀ t ≤ rank x, enumerate (fun i => decide (0 < tally x a l i)) t =
      enumerate (fun i => meets (rows x) (height x) a (x.2.1 i) l) t from this _ le_rfl
  intro t e
  induction t with
  | zero => rfl
  | succ t ih =>
    have y := ih (by omega)
    simp only [enumerate] at y ⊢
    have c : decide (0 < tally x a l t) = meets (rows x) (height x) a (x.2.1 t) l := by
      rw [tally,tab_in _ _ (show t < rank x from e)]
      rfl
    rw [scan,scan,← y]
    split_ifs with m n r
    · rfl
    · exact (n (c.symm.trans m)).elim
    · exact (m (c.trans r)).elim
    · rfl

theorem tally_paid (z : I → SectionAt F) (h : Budget T)
    (e : ∀ i, (rank (z i).1.1:ℝ)*(height (z i).1.1+1:ℝ) ≤ T i) :
    Paid F z (fun i => tally (z i).1.1 (z i).1.2 (z i).2) T := by
  have a := (Fixed.var (F:=F) (X:=SectionAt F)).fst.fst
  have v := Fixed.var (F:=F) (X:=(SectionAt F × ℕ) × ℕ)
  have q := v.fst.fst
  have x := q.fst.fst
  have s := x.fst.snd.fst
  have r := (((s.times s).times q.snd).inc v.snd)
  have d := (r.lt x.fst.fst.fst).both
    ((x.snd.fst.get v.fst.snd).get (q.fst.snd.snd.get r))
  exact a.fst.snd.snd.tableSum (a.fst.snd.fst.times a.fst.snd.fst)
    (d.branch (.num 1) (.num 0)) _ h e

theorem live_paid (z : I → SectionAt F) (h : Budget T)
    (e : ∀ i, (rank (z i).1.1:ℝ)*(height (z i).1.1+1:ℝ) ≤ T i) :
    Paid F z (fun i => live (z i).1.1 (z i).1.2 (z i).2) T := by
  have t := tally_paid z h e
  have n := Paid.input (F:=F) (a:=z) (T:=T)
  have a := Fixed.var (F:=F) (X:=Ids × ℕ)
  have w := (Fixed.var (F:=F) (X:=Ids)).fst
  have b (i) : (rank (z i).1.1:ℝ) ≤ T i :=
    (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ (height (z i).1.1+1:ℝ) by simp)).trans (e i)
  exact ((n.fst.fst.fst.snd.snd.pair t).seq
    (w.enumerate ((Fixed.num 0).lt (a.fst.snd.get a.snd)) _ h b)).congr (fun _ => tally_live ..)

/-! Narrow matrix products on s squared rows have leading work equal to s squared plus s times the number of active identifiers, multiplied by the number of columns. -/
def factor (δ : ℝ) (x : Batch F) : ℝ := (cols x:ℝ) * (height x:ℝ)^δ

def bill (δ : ℝ) (x : Batch F) (b : ℕ) :=
  factor δ x * (height x + (step x:ℝ)*b)

theorem Sized.thin_bill (v : Sized x) (δ : ℝ) (b : ℕ) :
    narrowTime (2+δ) (height x) b (cols x) = bill δ x b := by
  have e : (height x:ℝ) = (step x:ℝ)*step x := Nat.cast_mul _ _
  have y : Real.sqrt (height x) = step x := by
    rw [e,Real.sqrt_mul_self (by positivity)]
  have h : (0:ℝ) < step x := Nat.cast_pos.mpr v.pos
  have m : (0:ℝ) < height x := Nat.cast_pos.mpr v.positive
  rw [narrowTime,wideTime,y,show 2+δ-1 = 1+δ by ring,
    Real.rpow_add m,Real.rpow_one,bill,factor,e]
  field_simp

theorem Sized.enough (v : Sized x) (q : 0 ≤ δ) :
    (cols x:ℝ) ≤ factor δ x :=
  le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (Nat.one_le_cast.mpr v.positive) q)

theorem Sized.basic (v : Sized x) (q : 0 ≤ δ) (b : ℕ) :
    (height x:ℝ)*cols x ≤ bill δ x b := by
  rw [mul_comm,bill]
  exact mul_le_mul (v.enough q) (le_add_of_nonneg_right (by positivity))
    (by positivity) (by unfold factor;positivity)

theorem Sized.copies (v : Sized x) (q : 0 ≤ δ) (b : ℕ) :
    (b:ℝ)*cols x ≤ bill δ x b := by
  rw [mul_comm,bill]
  exact mul_le_mul (v.enough q)
    ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr v.pos)).trans
      (le_add_of_nonneg_left (by positivity))) (by positivity) (by unfold factor;positivity)

/-! The two extracted rectangles and the entire mask inspection fit the charge for a window. In particular k bounds the scan length and the smaller local count governs the products. -/
theorem Sized.base (v : Sized x) (q : 0 ≤ δ) (b : ℕ) :
    1 ≤ bill δ x b ∧ (cols x:ℝ) ≤ bill δ x b ∧ (height x:ℝ) ≤ bill δ x b := by
  have h := v.basic q b
  have c : 1 ≤ (cols x:ℝ) := Nat.one_le_cast.mpr (v.positive.trans_le v.tall)
  have m : 1 ≤ (height x:ℝ) := Nat.one_le_cast.mpr v.positive
  exact ⟨(one_le_mul_of_one_le_of_one_le m c).trans h,
    (le_mul_of_one_le_left (by positivity) m).trans h,
    (le_mul_of_one_le_right (by positivity) c).trans h⟩

theorem Sized.rects (v : Sized x) (q : 0 ≤ δ) (b : ℕ) :
    let y := bill δ x b
    ((height x:ℝ) ≤ y ∧ (b:ℝ) ≤ y ∧ (height x:ℝ)*b ≤ y) ∧
    ((b:ℝ) ≤ y ∧ (cols x:ℝ) ≤ y ∧ (b:ℝ)*cols x ≤ y) := by
  obtain ⟨_,c,g⟩ := v.base q b
  have e := v.copies q b
  have h : (b:ℝ) ≤ bill δ x b :=
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (v.positive.trans_le v.tall))).trans e
  exact ⟨⟨g,h,by rw [mul_comm];exact (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr v.tall) (by positivity)).trans e⟩,h,c,e⟩

theorem Sized.scan (v : Sized x) (q : 0 ≤ δ) (b : ℕ) :
    (rank x:ℝ)*(height x+1:ℝ) ≤ (2:ℕ) * bill δ x b := by
  have a : (rank x:ℝ) ≤ cols x := Nat.cast_le.mpr v.thin
  obtain ⟨_,c,_⟩ := v.base q b
  have g := (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) (height x)))
  have h := v.basic q b
  push_cast
  linarith

/-! Charge the two arrays for one call to rectangular multiplication. The selected identifiers are read through the same list when copying both factors. -/
abbrev Chosen (F : Type) := SectionAt F × Ids

def arguments (z : Chosen F) :=
  (block z.1.1.1 z.1.1.2 z.1.2 z.2,cols z.1.1.1)

theorem copy_paid (q : 0 ≤ δ) (z : I → Chosen F)
    (d : ∀ i, Sized (z i).1.1.1) :
    Paid F z (fun i => arguments (z i))
      (fun i => bill δ (z i).1.1.1 (z i).2.1) := by
  have v := Fixed.var (F:=F) (X:=Chosen F)
  have t := v.fst.fst.fst.fst
  have m := t.snd.fst.times t.snd.fst
  have k := v.snd.fst
  have p := t.fst.snd
  have w := Fixed.var (F:=F) (X:=(Chosen F × ℕ) × ℕ)
  have u := w.fst.fst
  have b := u.fst.fst.fst.snd.snd
  have row := u.fst.fst.snd.snd.get (((u.seq m).times u.fst.snd).inc w.fst.snd)
  have s := u.snd.snd
  have a := (b.fst.get row).get (s.get w.snd)
  have c := (b.snd.get (s.get w.fst.snd)).get w.snd
  let T := fun i => bill δ (z i).1.1.1 (z i).2.1
  have h : Budget T := fun i => ((d i).base q _).1
  have r := m.payRect k a z h (fun i => ((d i).rects q _).1)
  have l := k.payRect p c z h (fun i => ((d i).rects q _).2)
  exact (((m.pair k).paid z h).pair (r.pair l)).pair (p.paid z h)

/-! One executable window. All mask reads, list insertions, copies, recursive products, additions and control flow are covered by the same bound. -/
def names (z : SectionAt F) := live z.1.1 z.1.2 z.2
def price (δ : ℝ) (z : SectionAt F) := bill δ z.1.1 (names z).1

theorem paid_names (q : 0 ≤ δ) (z : I → SectionAt F) (d : ∀ i, Sized (z i).1.1) :
    Paid F z (fun i => names (z i)) (fun i => price δ (z i)) := by
  let U := fun i => ((2:ℕ):ℝ)*price δ (z i)
  have h : Budget U := by
    intro i
    exact one_le_mul_of_one_le_of_one_le (by norm_num) ((d i).base q _).1
  exact (live_paid z h (fun i => (d i).scan q _)).grow 2 (fun _ => le_rfl)

theorem single_paid (P : ProductSpec F (2+δ) Thin) (q : 0 ≤ δ)
    (z : I → SectionAt F) (d : ∀ i, Sized (z i).1.1) :
    Paid F z (fun i => single (z i).1.1 (z i).1.2 (z i).2) (fun i => price δ (z i)) := by
  let c := fun i => (z i,names (z i))
  let x := fun i => (arguments (c i)).1
  let t := fun i => cols (z i).1.1
  have l := paid_names q z d
  have b := copy_paid q c d
  have p := P.narrow (by linarith) x t (fun i => (d i).positive) (fun i => (d i).tall)
  exact ((Paid.input.pair l).seq b).seq
    (p.mono (U:=fun i => price δ (z i)) (fun i => ((d i).thin_bill δ (names (z i)).1).le))

/-! Aggregate inner widths for the actual partition and lists. With at most c times s supports at any axis, their contribution is bounded by c times the axis count plus twice s times the number of updates. -/
section
variable {c : ℕ}

structure Fit (x : Batch F) (c : ℕ) : Prop extends Sized x, Covers x where
  sparse : Sparse (rows x) (rank x) (c*step x) x.2.1

def volume (x : Batch F) (l : ℕ) := height x + step x*(live x (arrange x) l).1
def allowance (x : Batch F) (c : ℕ) := (c+2)*rows x + 2*rank x*step x
def time (δ : ℝ) (x : Batch F) (c : ℕ) := factor δ x * allowance x c

theorem Sized.windows (v : Sized x) : count x * height x ≤ 2*rows x := by
  rw [count,add_mul,one_mul]
  have := Nat.div_mul_le_self (rows x) (height x)
  have := v.room
  omega

theorem Fit.inner (d : Fit x c) :
    step x*(∑ l ∈ range (count x), (live x (arrange x) l).1) ≤
      2*rank x*step x + rows x*c := by
  apply Nat.le_of_mul_le_mul_left _ d.pos
  have h := d.family.w7 d.sparse d.positive (count x)
  unfold live arrange
  rw [← mul_assoc]
  exact h.trans (by unfold height; apply le_of_eq; ring)

theorem Fit.combined (d : Fit x c) :
    ∑ l ∈ range (count x), volume x l ≤ allowance x c := by
  simp only [volume,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul]
  exact (add_le_add d.windows d.inner).trans (by unfold allowance;apply le_of_eq;ring)

theorem Fit.cost (d : Fit x c) (δ : ℝ) :
    ∑ l ∈ range (count x), price δ ((x,arrange x),l) ≤ time δ x c := by
  have e (l : ℕ) : price δ ((x,arrange x),l) = factor δ x * (volume x l:ℝ) := by
    dsimp only [price,bill,names,volume]; push_cast;rfl
  simp only [e,← mul_sum,time]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor;positivity)
  exact_mod_cast d.combined

/-! Sorting and final placement are bounded by the area of the dense output. This is where the bound k ≤ number of columns is used. -/
theorem Sized.dims (d : Sized x) : 0 < rows x ∧ 0 < cols x :=
  ⟨d.positive.trans_le d.room,d.positive.trans_le d.tall⟩

theorem Sized.area (d : Sized x) (q : 0 ≤ δ) (c : ℕ) :
    (rows x:ℝ)*cols x ≤ time δ x c := by
  rw [time,mul_comm]
  have e : rows x ≤ allowance x c := by
    unfold allowance
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < c+2)).trans (Nat.le_add_right _ _)
  exact mul_le_mul (d.enough q) (Nat.cast_le.mpr e) (by positivity) (by unfold factor;positivity)

theorem Sized.rect (d : Sized x) (q : 0 ≤ δ) (c : ℕ) :
    (rows x:ℝ) ≤ time δ x c ∧ (cols x:ℝ) ≤ time δ x c ∧
      (rows x:ℝ)*cols x ≤ time δ x c := by
  obtain ⟨r,p⟩ := d.dims
  exact ⟨(le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr p)).trans (d.area q c),
    (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr r)).trans (d.area q c),d.area q c⟩

theorem Sized.one (d : Sized x) (q : 0 ≤ δ) (c : ℕ) :
    1 ≤ time δ x c := (Nat.one_le_cast.mpr d.dims.1).trans (d.rect q c).1

theorem Sized.layout_bound (d : Sized x) (q : 0 ≤ δ) (c : ℕ) :
    setupTime (rows x) (rank x) ≤ (6:ℕ) * time δ x c := by
  have r : (1:ℝ) ≤ rows x := Nat.one_le_cast.mpr d.dims.1
  have p : (1:ℝ) ≤ cols x := Nat.one_le_cast.mpr d.dims.2
  have y : (rank x:ℝ) ≤ cols x := Nat.cast_le.mpr d.thin
  rw [setupTime]
  calc
    _ ≤ (3*(rows x:ℝ))*(2*(cols x:ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = (6:ℕ)*((rows x:ℝ)*cols x) := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (d.area q c) (by positivity)

/-! The number of occupied supports varies across windows. The tabulation loop pays the sum of the corresponding products, not a worst-case product times the number of windows. -/
def linedInput (x : Batch F) := (x,arrange x)
def scope (x : Batch F) : Scope := ((rows x,rank x),x.2.1)

theorem paid_arrange (q : 0 ≤ δ) (x : I → Batch F) (c : I → ℕ)
    (d : ∀ i, Sized (x i)) :
    Paid F x (fun i => linedInput (x i)) (fun i => time δ (x i) (c i)) := by
  let T := fun i => time δ (x i) (c i)
  have v := Fixed.var (F:=F) (X:=Batch F)
  have b : Budget T := fun i => (d i).one q _
  have h := ((v.fst.fst.fst.pair v.fst.snd.snd).pair v.snd.fst).paid x b
  have a := (layout_paid (F:=F) (fun i => scope (x i))).grow (U:=T) 6
    (fun i => (d i).layout_bound q _)
  exact Paid.input.pair (h.seq a)

theorem layers_paid (P : ProductSpec F (2+δ) Thin) (q : 0 ≤ δ)
    (x : I → Batch F) (c : I → ℕ) (d : ∀ i, Fit (x i) (c i)) :
    Paid F (fun i => linedInput (x i)) (fun i => layers (x i) (arrange (x i)))
      (fun i => time δ (x i) (c i)) := by
  let u := fun i => linedInput (x i)
  let k := fun i => count (x i)
  let U := fun i l => price δ (u i,l)
  have v : Budget (fun i => time δ (x i) (c i)) := fun i => (d i).one q _
  have w := (Fixed.var (F:=F) (X:=Batch F × Order)).fst.fst
  have s := w.snd.fst
  have e := ((w.fst.fst.quot (s.times s)).inc (.num 1)).paid u v
  refine Paid.sumTab (n:=k) (U:=U)
    (f:=fun i l => single (x i) (arrange (x i)) l) v (fun i l _ => ((d i).base q _).1)
    1 (fun i => by rw [Nat.cast_one,one_mul];exact (d i).cost δ)
    e ((Fixed.lit 0).empty.empty.paid u v) ?_
  exact single_paid P q (fun i : Tick k => (u i.1,i.2.val)) (fun i => (d i.1).toSized)

end

/-! Every actual row of the requested product is obtained from exactly one window. The argument needs only a supporting superset, so cancellation and zero-valued updates cause no difficulty. -/
theorem single_in (m : Sized x) (v : Valid (rows x) a) (e : i < rows x) (g : j < cols x) :
    single x a (a.1 i / height x) (a.1 i % height x) j =
      let d := live x a (a.1 i / height x)
      ∑ k : Fin d.1, x.2.2.1 i (d.2 k.val) * x.2.2.2 (d.2 k.val) j := by
  have b := Nat.mod_lt (a.1 i) m.positive
  dsimp only [single,wide,block]
  rw [rectangle_in _ b g]
  apply sum_congr rfl
  intro k _
  rw [first,second,rectangle_in _ b k.isLt,rectangle_in _ k.isLt g,
    Nat.div_add_mod,v.back _ e]

theorem single_correct (m : Sized x) (q : Covers x)
    (v : Valid (rows x) a) (e : i < rows x) (g : j < cols x) :
    single x a (a.1 i / height x) (a.1 i % height x) j =
      dot x.2.2.1 x.2.2.2 (rank x) i j := by
  rw [single_in m v e g]
  exact list_all (active_list _ _ _ _ _ _)
    (fun k => x.2.2.1 i k * x.2.2.2 k j) (fun k b u =>
      present v e m.positive (q.support i e k b (left_ne_zero_of_mul u)))

theorem correct (m : Sized x) (q : Covers x) (e : i < rows x) (g : j < cols x) :
    run x i j = dot x.2.2.1 x.2.2.2 (rank x) i j := by
  have w : Valid (rows x) (arrange x) := layout_ok ..
  have l : (arrange x).1 i / height x < count x :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (w.place _ e).le)
  dsimp only [run,collect,layers]
  rw [rectangle_in _ e g,tab_in _ _ l]
  exact single_correct m q w e g

/-! Read the computed rows through the forward address table. A quotient selects the window and a remainder the requested row, each by one scalar index operation. -/
section
variable {c : ℕ}

abbrev Cache (F : Type) := (Batch F × Order) × Mem (Grid F)

theorem collect_paid (q : 0 ≤ δ) (z : I → Cache F) (c : I → ℕ)
    (d : ∀ i, Sized (z i).1.1) :
    Paid F z (fun i => collect (z i).1.1 (z i).1.2 (z i).2)
      (fun i => time δ (z i).1.1 (c i)) := by
  have v := (Fixed.var (F:=F) (X:=Cache F)).fst.fst.fst.fst
  have w := Fixed.var (F:=F) (X:=(Cache F × ℕ) × ℕ)
  have y := w.fst.fst
  have s := y.fst.fst.fst.snd.fst
  have h := s.times s
  have i := y.fst.snd.fst.get w.fst.snd
  have r := ((y.snd.get (i.quot h)).get (i.rem h)).get w.snd
  exact v.fst.payRect v.snd r z (fun i => (d i).one q _) (fun i => (d i).rect q _)

/-! W.6 buffered update multiplication, including construction of an interval order and all copies. The uniform executable is given the masks and both factors. It never receives a permutation or the overlap constant. -/
theorem paid_run (q : 0 < δ) (x : I → Batch F) (c : I → ℕ)
    (d : ∀ i, Fit (x i) (c i)) :
    Paid F x (fun i => run (x i)) (fun i => time δ (x i) (c i)) := by
  have a := paid_arrange q.le x c (fun i => (d i).toSized)
  have b := layers_paid (thin_product F δ q) q.le x c d
  let z := fun i => (linedInput (x i),layers (x i) (arrange (x i)))
  exact a.seq ((Paid.input.pair b).seq (collect_paid q.le z c (fun i => (d i).toSized)))

end

end

end NR53.Windows
