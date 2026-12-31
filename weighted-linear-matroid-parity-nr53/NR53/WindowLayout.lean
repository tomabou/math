import NR53.WindowOrder
import NR53.WindowHierarchy
import NR53.WindowPlaceCost

/-! Facts about positions in one stable partition. Ties retain order, and an intervening position between two equal keys necessarily has that key. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}

section

theorem keys_mono (d : ∀ i < n, f i ≤ m) (x : i < n) (y : j < n)
    (e : (stable n m f).1 i ≤ (stable n m f).1 j) : f i ≤ f j :=
  le_of_not_gt (fun w => e.not_gt (Seats.key_lt d y x w))

theorem tied (d : ∀ i < n, f i ≤ m) (x : i < n)
    (e : (stable n m f).1 i ≤ (stable n m f).1 j) (u : f i = f j) : i ≤ j :=
  le_of_not_gt (fun w => e.not_gt (Seats.stable d x w u.symm))

variable {a : Order}

def keys (n : ℕ) (a : Order) (u : Mem Bool) :=
  tab 0 n (fun i => if u (a.2 i) then 1 else 0)

def part (n : ℕ) (a : Order) (u : Mem Bool) := comp n a (stable n 1 (keys n a u))

theorem keys_one (n : ℕ) (a : Order) (u : Mem Bool) :
    ∀ i < n, keys n a u i ≤ 1 := by
  intro i m
  rw [keys,tab_in _ _ m];split <;> omega

theorem Valid.part (v : Valid n a) (u : Mem Bool) : Valid n (Windows.part n a u) :=
  v.comp (.stable (keys_one n a u))

theorem part_place (n : ℕ) (a : Order) (u : Mem Bool) (e : i < n) :
    (part n a u).1 i = (stable n 1 (keys n a u)).1 (a.1 i) :=
  by simp only [part,comp,tab_in _ _ e]

theorem key_at (v : Valid n a) (e : i < n) (u : Mem Bool) :
    keys n a u (a.1 i) = if u i then 1 else 0 := by
  rw [keys,tab_in _ _ (v.place _ e),v.back _ e]

theorem middle (v : Valid n a) (x : i < n) (y : j < n) (q : k < n)
    (e : u i = u j) (l : (part n a u).1 i ≤ (part n a u).1 k)
    (b : (part n a u).1 k ≤ (part n a u).1 j) :
    u i = u k ∧ a.1 i ≤ a.1 k ∧ a.1 k ≤ a.1 j := by
  rw [part_place n a u x,part_place n a u q] at l
  rw [part_place n a u q,part_place n a u y] at b
  have t : keys n a u (a.1 i) = keys n a u (a.1 j) := by
    rw [key_at v x,key_at v y,e]
  have c := keys_mono (keys_one n a u) (v.place _ x) (v.place _ q) l
  have d := keys_mono (keys_one n a u) (v.place _ q) (v.place _ y) b
  have m := le_antisymm c (d.trans_eq t.symm)
  refine ⟨?_,tied (keys_one n a u) (v.place _ x) l m,
    tied (keys_one n a u) (v.place _ q) b (m.symm.trans t)⟩
  rw [key_at v x,key_at v q] at m
  cases g : u i <;> cases h : u k <;> simp_all

end

/-! A stable binary partition makes its own set consecutive. Previously ordered subsets and disjoint supports keep their contiguity. -/
section
variable {a z : Order}

def Lined (n : ℕ) (a : Order) (u : Mem Bool) :=
  ∀ i < n, ∀ j < n, ∀ q < n, u i → u j →
    a.1 i ≤ a.1 q → a.1 q ≤ a.1 j → u q

theorem lined_part (d : Valid n a) (u : Mem Bool) : Lined n (part n a u) u := by
  intro i x j y q z h e l b
  exact (middle d x y z (h.trans e.symm) l b).1.symm.trans h

theorem Lined.keep {w₀ : Mem Bool} (v : Lined n a u) (d : Valid n a)
    (e : group n u ⊆ group n w₀ ∨ Disjoint (group n u) (group n w₀)) :
    Lined n (part n a w₀) u := by
  intro i x j y q z h g l b
  have m : w₀ i = w₀ j := by
    have p := mem_group.mpr ⟨x,h⟩
    have r := mem_group.mpr ⟨y,g⟩
    rcases e with f|f
    · exact (mem_group.mp (f p)).2.trans (mem_group.mp (f r)).2.symm
    · have i₀ : w₀ i ≠ true := fun t => disjoint_left.mp f p (mem_group.mpr ⟨x,t⟩)
      have j₀ : w₀ j ≠ true := fun t => disjoint_left.mp f r (mem_group.mpr ⟨y,t⟩)
      rw [Bool.eq_false_iff.mpr i₀,Bool.eq_false_iff.mpr j₀]
  obtain ⟨_,e₁,e₂⟩ := middle d x y z m l b
  exact v i x j y q z h g e₁ e₂

end

/-! Linear cost per binary partition. The old inverse permutation translates the physical support tag at each position to a single bit. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Partition := ℕ × Order × Mem Bool

theorem part_paid (x : I → Partition) (v : Budget T)
    (e : ∀ i, ((x i).1:ℝ) ≤ T i) (b : ∀ i, 2 ≤ T i) :
    Paid F x (fun i => part (x i).1 (x i).2.1 (x i).2.2) T := by
  have a := Fixed.var (F:=F) (X:=Partition)
  have w := Fixed.var (F:=F) (X:=Partition × ℕ)
  have g := w.fst.snd.snd.get (w.fst.snd.fst.snd.get w.snd)
  have r := a.fst.payTab (.num 0) (g.branch (.num 1) (.num 0)) x v e
  have q := ((a.fst.pair (.num 1)).paid x v).pair r
  have c := q.seq (stable_paid _ v e (by intro i; norm_num;exact b i))
  exact (Paid.input.fst.pair (Paid.input.snd.fst.pair c)).seq (comp_paid _ v e)

abbrev Scope := (ℕ × ℕ) × Mem (Mem Bool)

def order (n k : ℕ) (R : Mem (Mem Bool)) :=
  stable k n (sizes n k R)

theorem order_paid (x : I → Scope) (v : Budget T)
    (e : ∀ i, (((x i).1.1+1:ℕ):ℝ) ≤ T i)
    (b : ∀ i, ((x i).1.2:ℝ)*((x i).1.1+1:ℝ) ≤ T i) :
    Paid F x (fun i => order (x i).1.1 (x i).1.2 (x i).2) T := by
  have a := (Fixed.var (F:=F) (X:=Scope)).fst
  have w := Fixed.var (F:=F) (X:=(Scope × ℕ) × ℕ)
  have c := (w.fst.fst.snd.get w.fst.snd).get w.snd
  have g := a.snd.tableSum a.fst (c.branch (.num 1) (.num 0)) x v b
  have r (i) : ((x i).1.2:ℝ) ≤ T i :=
    (le_mul_of_one_le_right (by positivity) (show 1 ≤ ((x i).1.1+1:ℝ) by simp)).trans (b i)
  exact (((a.snd.pair a.fst).paid x v).pair g).seq (stable_paid _ v r e)

end

/-! Process supports in order of nondecreasing size. A stable pass preserves every earlier interval, so after the last pass all supports are intervals simultaneously. -/
def passes (n : ℕ) (R : Mem (Mem Bool)) (ids : Mem ℕ) :=
  scan (initial n) (fun j a => part n a (R (ids j)))

def layout (n k : ℕ) (R : Mem (Mem Bool)) := passes n R (order n k R).2 k

theorem valid_order (n k : ℕ) (R : Mem (Mem Bool)) : Valid k (order n k R) :=
  .stable (sizes_bounded n k R)

theorem passes_ok (n : ℕ) (R : Mem (Mem Bool)) (ids : Mem ℕ) (t : ℕ) :
    Valid n (passes n R ids t) := by
  induction t with
  | zero => exact .initial n
  | succ t ih => exact ih.part _

theorem layout_ok (n k : ℕ) (R : Mem (Mem Bool)) : Valid n (layout n k R) := passes_ok ..

theorem NestedRows.passes_lined (q : NestedRows n k R) (l : t ≤ k) (a : i < k)
    (h : (order n k R).1 i < t) : Lined n (passes n R (order n k R).2 t) (R i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    let z := order n k R
    have d : Valid k z := valid_order n k R
    have y : t < k := l
    have b := d.axis t y
    change Lined n (part n (passes n R z.2 t) (R (z.2 t))) (R i)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with m|m
    · have e : z.2 t = i := by change z.1 i = t at m;rw [← m];exact d.back i a
      rw [e]
      exact lined_part (passes_ok ..) _
    · have e : z.1 i ≤ z.1 (z.2 t) := by rw [d.forth _ y];exact m.le
      exact (ih y.le m).keep (passes_ok ..) (q.separate a b
        (keys_mono (sizes_bounded _ _ _) a b e))

theorem NestedRows.lined (q : NestedRows n k R) (e : i < k) :
    Lined n (layout n k R) (R i) :=
  q.passes_lined le_rfl e ((valid_order _ _ _).place _ e)

/-! Explicit charge for the stable partitions, the initial pair of address maps and the sort of the support sizes. The permutation is generated from the masks alone. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Run := Scope × Mem ℕ

def setupTime (n k : ℕ) := (n+2:ℝ)*(k+1:ℝ)

theorem setup_le (n k : ℕ) : (n:ℝ)+2 ≤ setupTime n k :=
  le_mul_of_one_le_right (by positivity) (by simp)

theorem setup_many (n k : ℕ) : (k:ℝ)*(n+2:ℝ) ≤ setupTime n k := by
  rw [setupTime,mul_comm];gcongr;simp

theorem passes_paid (x : I → Run) :
    Paid F x (fun i => passes (x i).1.1.1 (x i).1.2 (x i).2 (x i).1.1.2)
      (fun i => setupTime (x i).1.1.1 (x i).1.1.2) := by
  let k := fun i => (x i).1.1.2
  let n := fun i => (x i).1.1.1
  let s := fun i => passes (n i) (x i).1.2 (x i).2
  have b (i) : 2 ≤ (n i:ℝ) + 2 := by simp
  have u : Budget (fun i => (n i:ℝ) + 2) := fun i => (by norm_num : (1:ℝ) ≤ 2).trans (b i)
  have h := u.grow (fun i => setup_le (n i) (k i))
  have a := Fixed.var (F:=F) (X:=Run)
  refine Paid.loop (s:=s) (n:=k) h u 1 (fun i => by simpa using setup_many (n i) (k i))
    (a.fst.fst.snd.paid x h) (init_paid (fun v : Run => v.1.1.1) a.fst.fst.fst x h
      (fun i => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (setup_le _ _))) ?_
  have w := Fixed.var (F:=F) (X:=(Run × ℕ) × Order)
  have y := w.fst.fst
  let z := fun j : Tick k => ((x j.1,j.2.val),s j.1 j.2.val)
  have p := (y.fst.fst.fst.pair (w.snd.pair (y.fst.snd.get (y.snd.get w.fst.snd)))).paid
    z (fun j => u j.1)
  exact p.seq (part_paid _ (fun j => u j.1)
    (fun _ => le_add_of_nonneg_right (by norm_num)) (fun j => b j.1))

theorem layout_paid (x : I → Scope) :
    Paid F x (fun i => layout (x i).1.1 (x i).1.2 (x i).2)
      (fun i => setupTime (x i).1.1 (x i).1.2) := by
  have d := order_paid (F:=F) x (T:=fun i => setupTime (x i).1.1 (x i).1.2)
    (fun i => (show (1:ℝ) ≤ (x i).1.1 + 2 by linarith [Nat.cast_nonneg (α:=ℝ) (x i).1.1]).trans (setup_le _ _))
    (fun i => by push_cast;exact (by linarith : ((x i).1.1:ℝ)+1 ≤ (x i).1.1+2).trans (setup_le _ _))
    (fun i => le_trans (mul_le_mul_of_nonneg_left (by linarith : ((x i).1.1:ℝ)+1 ≤ (x i).1.1+2)
      (Nat.cast_nonneg _)) (setup_many _ _))
  exact (Paid.input.pair d.snd).seq (passes_paid _)

end

/-! Compute the active update identifiers of one window by a scalar scan of that window. Positions outside the last window of the axis array have no occupancy. -/
section
variable {a z : Order}

def bit (n h : ℕ) (a : Order) (u : Mem Bool) (l j : ℕ) :=
  decide (h*l+j < n) && u (a.2 (h*l+j))

def meets (n h : ℕ) (a : Order) (u : Mem Bool) (l : ℕ) :=
  decide (0 < totalN h (fun j => if bit n h a u l j then 1 else 0))

def active (n h k : ℕ) (a : Order) (R : Mem (Mem Bool)) (l : ℕ) :=
  enumerate (fun i => meets n h a (R i) l) k

theorem meets_iff : meets n h a u l = true ↔
    ∃ j < h, h*l+j < n ∧ u (a.2 (h*l+j)) = true := by
  rw [meets,decide_eq_true_eq,← group_card,card_pos]
  simp only [Finset.Nonempty,mem_group,bit,Bool.and_eq_true,decide_eq_true_eq]

theorem present (d : Valid n a) (e : i < n) (p : 0 < h) (r : u i = true) :
    meets n h a u (a.1 i/h) = true := by
  apply meets_iff.mpr
  refine ⟨a.1 i % h,Nat.mod_lt _ p,?_⟩
  rw [Nat.div_add_mod,d.back _ e]
  exact ⟨d.place _ e,r⟩

theorem active_list (n h k : ℕ) (a : Order) (R : Mem (Mem Bool)) (l : ℕ) :
    Lists (fun i => meets n h a (R i) l) k (active n h k a R l) :=
  enumerate_spec ..

end

end NR53.Windows
