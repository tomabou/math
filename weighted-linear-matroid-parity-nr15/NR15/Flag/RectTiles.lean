import NR53.ScanIds
import NR15.Flag.Scatter
import NR15.Run.Compile

/-! Scatter a Cartesian set of entries directly by physical name.
The rectangle need not have nonzero area. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical.Tile
open NR53 NR15.Run Finset
open scoped Classical
variable {F X Y : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {a : ι → X}
    {A B : Ids} {m n i j k : ℕ} {g v : Grid Y}


def cells (A B : Ids) := A.1*B.1
def row (A B : Ids) (i : ℕ) := A.2 (i / B.1)
def col (B : Ids) (i : ℕ) := B.2 (i % B.1)
def write (A B : Ids) (g : Grid Y) (i : ℕ) (v : Grid Y) :=
  store v (row A B i) (store (v (row A B i)) (col B i) (g (row A B i) (col B i)))
def paste (A B : Ids) (g v : Grid Y) := scan v (write A B g) (cells A B)
def names (A : Ids) := (range A.1).image A.2

theorem visit (h : i ∈ names A) (q : j ∈ names B) :
    ∃ t < cells A B, row A B t = i ∧ col B t = j := by
  obtain ⟨p,u,rfl⟩ := mem_image.mp h
  obtain ⟨r,w,rfl⟩ := mem_image.mp q
  have y := mem_range.mp u
  have z := mem_range.mp w
  refine ⟨r+B.1*p,?_,?_,?_⟩
  · have e := Nat.mul_le_mul_left B.1 y
    rw [cells,Nat.mul_comm A.1 B.1]
    rw [Nat.mul_succ] at e
    omega
  · simp [row,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt z),Nat.div_eq_of_lt z]
  simp [col,Nat.mod_eq_of_lt z]

theorem inside (t : ℕ) (h : t < cells A B) :
    row A B t ∈ names A ∧ col B t ∈ names B := by
  have p : 0 < B.1 := Nat.pos_of_ne_zero (by intro x; simp [cells,x] at h)
  exact ⟨mem_image.mpr ⟨_,mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr h),rfl⟩,
    mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt t p),rfl⟩⟩

theorem seen (t : ℕ) (h : t < n) (u : row A B t = i) (w : col B t = j) :
    scan v (write A B g) n i j = g i j := by
  induction n with
  | zero => omega
  | succ n ih =>
    change write A B g n _ i j = _
    unfold write
    by_cases p : i = row A B n
    · rw [p, store_same]
      by_cases q : j = col B n
      · rw [q,store_same]
      rw [store_other _ _ q,← p]
      exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ h) (mt (congrArg (col B)) (by rw [w]; exact q)))
    rw [store_other _ _ p]
    exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ h) (mt (congrArg (row A B)) (by rw [u]; exact p)))

theorem untouched (h : ∀ t < n, row A B t = i → col B t ≠ j) :
    scan v (write A B g) n i j = v i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := ih (fun t w => h t (by omega))
    change write A B g n _ i j = _
    unfold write
    by_cases p : i = row A B n
    · rw [p,store_same,store_other _ _ (h n (Nat.lt_succ_self _) p.symm).symm,← p]
      exact b
    rw [store_other _ _ p]; exact b

theorem value :
    paste A B g v i j = if i ∈ names A ∧ j ∈ names B then g i j else v i j := by
  split
  next h =>
    obtain ⟨t,m,a,b⟩ := visit h.1 h.2
    exact seen t m a b
  next h =>
    apply untouched
    rintro t m rfl rfl
    exact h (inside t m)

theorem paid {r c : X → Ids} {f : (X × ℕ) × ℕ → Y} {v : X → Grid Y}
    (fr : Fixed F r) (fc : Fixed F c) (ff : Fixed F f) (fv : Fixed F v)
    (u : Budget T) (h : ∀ i, (cells (r (a i)) (c (a i)):ℝ) ≤ T i) :
    Paid F a (fun i => paste (r (a i)) (c (a i)) (fun p q => f ((a i,p),q)) (v (a i))) T := by
  have b := (fr.pair fc).seq (show Fixed F (fun x : Ids × Ids => cells x.1 x.2) by circuit)
  have p := ((Fixed.var.fst.seq (fr.pair fc)).pair (Fixed.var (F:=F) (X:=X × ℕ)).snd).seq
    (show Fixed F (fun x : (Ids × Ids) × ℕ => row x.1.1 x.1.2 x.2) by circuit)
  have q := ((Fixed.var.fst.seq fc).pair (Fixed.var (F:=F) (X:=X × ℕ)).snd).seq
    (show Fixed F (fun x : Ids × ℕ => col x.1 x.2) by circuit)
  have t := ((Fixed.var.fst.pair p).pair q).seq ff
  exact NR15.Root.DNS.payScan b fv (Fixed.var.snd.put (Fixed.var.fst.seq p)
    ((Fixed.var.snd.get (Fixed.var.fst.seq p)).put (Fixed.var.fst.seq q) (Fixed.var.fst.seq t))) u h

end NR15.Flag.Numerical.Tile

