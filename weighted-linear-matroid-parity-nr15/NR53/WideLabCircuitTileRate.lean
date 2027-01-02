import NR53.WideLabCircuitTop

/-! A single scan inverts the local listing of each cut in its original coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew Elim
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ} {X : Type}
  {a : Ids} {l k i j q b r t : ℕ} {e : Fin m ↪ Fin n}
  {u v : Fin n} {L S : Set (Fin n)} {p : Fin n → ℤ}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)} {Z : Form F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ} {σ δ : ℝ} {z : Palette}

def invertIds (a : Ids) := scan (fun _ => 0) (fun i x => store x (a.2 i) i)

theorem invert_ids_at (u : ∀ i < a.1, ∀ j < a.1, a.2 i = a.2 j → i = j)
    (h : i < l) (p : l ≤ a.1) : invertIds a l (a.2 i) = i := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [invertIds,scan]
    by_cases e : i = l
    · rw [e,store_same]
    rw [store_other _ _ (fun d => e (u _ (by omega) _ (by omega) d))]
    exact ih (by omega) (by omega)

theorem Listed.address (q : Listed a L) (h : u ∈ L) :
    let i := invertIds a a.1 u.val
    i < a.1 ∧ a.2 i = u.val := by
  obtain ⟨_,v,w⟩ := listed_iff.mp q
  obtain ⟨l,b,d⟩ := v u h
  dsimp only
  rw [← d,invert_ids_at w b le_rfl]
  exact ⟨b,rfl⟩

theorem paid_invert (x : ι → Ids) (v : Budget T) (h : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => invertIds (x i) (x i).1) T := by
  let u := Fixed.var (F:=F) (X:=(Ids × ℕ) × Mem ℕ)
  exact Fixed.left.payScan (Fixed.num 0).empty
    (u.snd.put (u.fst.fst.snd.get u.fst.snd) u.fst.snd) x v h

/-! Split the long matrix dimension into batches as tall as the local active set. The last, possibly empty, batch is also charged. -/
section

abbrev Tile (F : Type) := (Leaf F × ℕ) × Grid F
abbrev Sheet (F : Type) := Mem ℕ × Mem (Grid F)

namespace Tile
variable (x : Tile F)

def cells := x.1.1.1.1.group
def keys := x.1.1.1.1.keys
def height := x.keys.1 + 1
def width := x.cells.1 + x.height
def total := x.1.2
def count := x.total / x.height + 1

def prior (p : ℕ) (i k : ℕ) := x.2 (p*x.height+i) (x.keys.2 k)
def delta (j k : ℕ) :=
  x.1.1.1.1.body k j - (if k = j then 1 else 0)
def after (k j : ℕ) := x.delta (x.cells.2 j) (x.keys.2 k)

def piece (p : ℕ) : Job F :=
  ((x.height,x.keys.1),rectangle x.height x.keys.1 (x.prior p),
    rectangle x.keys.1 x.width x.after)

def grids : Mem (Grid F) := tab (fun _ _ => 0) x.count (fun p => wide (x.piece p) x.width)
def sheet : Sheet F := (invertIds x.cells x.cells.1,x.grids)
def get (y : Sheet F) (i j : ℕ) := y.2 (i / x.height) (i % x.height) (y.1 j)

theorem pos : 0 < x.height := Nat.succ_pos _
theorem bound : x.height ≤ x.width := Nat.le_add_left _ _
theorem less : x.keys.1 ≤ x.height := Nat.le_succ _

theorem entry (p : i < x.total) (d : j < x.cells.1) :
    x.grids (i/x.height) (i%x.height) j =
    ∑ k : Fin x.keys.1, x.2 i (x.keys.2 k.val) * x.delta (x.cells.2 j) (x.keys.2 k.val) := by
  have z : i/x.height < x.count := Nat.lt_succ_of_le (Nat.div_le_div_right p.le)
  have a := Nat.mod_lt i x.pos
  have b : j < x.width := d.trans_le (Nat.le_add_right _ _)
  have f : i/x.height*x.height+i%x.height = i := by rw [mul_comm,add_comm,Nat.mod_add_div]
  simp only [grids,tab_in _ _ z,piece,wide,rectangle_in _ a b,dot]
  apply sum_congr rfl
  intro k _
  rw [rectangle_in _ a k.isLt,rectangle_in _ k.isLt b,prior,f,after]

end Tile

end

/-! A local product computes the correction to the identity on every real axis in the cell. Sparse rows are read only on the key list. -/
namespace Tile
variable {x : Tile F}

theorem delta_at (h : Shows x.1.1 z L S p M Z) (a : u ∈ L) (b : v ∈ S) :
    x.delta u.val v.val = M (axis F u) v - axis F u v := by
  unfold delta
  rw [h.matrix.read v b u a]
  simp [axis,Pi.single_apply,Fin.ext_iff]

theorem right (h : Shows x.1.1 z L S p M Z) (a : u ∈ L) (g : i < x.total)
    (y : Fin n → F) (e : ∀ j : Fin n, x.2 i j.val = y j) :
    x.2 i u.val + x.get x.sheet i u.val = y ⬝ᵥ M (axis F u) := by
  have c : Listed x.cells L := h.matrix.cells
  obtain ⟨s,l⟩ := c.address a
  rw [get,sheet]
  dsimp only
  rw [x.entry g s,l,e]
  have m := SparseMap.sparse_sum h.matrix.names
    (fun j => y j * (M (axis F u) j - axis F u j))
    (fun j v => by rw [h.matrix.fixed j v,sub_self,mul_zero])
    (fun j => x.2 i j * x.delta u.val j)
    (fun j v => by rw [e,x.delta_at h a v])
  refine Eq.trans (congrArg (y u + ·) m) ?_
  change y u + y ⬝ᵥ (M (axis F u) - axis F u) = _
  rw [dotProduct_sub,dot_axis]
  abel

end Tile

/-! All addressing inside each tile has constant cost, including the local inverse lookup. -/
section
variable {x : Tile F} {v₀ : X → Tile F} {a₀ : ι → Tile F}
namespace Tile

theorem fixed_cells (u : Fixed F v₀) : Fixed F (fun y => (v₀ y).cells) :=
  u.fst.fst.fst.fst.fst.fst

theorem fixed_keys (u : Fixed F v₀) : Fixed F (fun y => (v₀ y).keys) :=
  u.fst.fst.fst.fst.snd.fst

theorem fixed_height (u : Fixed F v₀) : Fixed F (fun y => (v₀ y).height) :=
  (fixed_keys u).fst.inc (.num 1)

theorem fixed_width (u : Fixed F v₀) : Fixed F (fun y => (v₀ y).width) :=
  (fixed_cells u).fst.inc (fixed_height u)

theorem fixed_count (u : Fixed F v₀) : Fixed F (fun y => (v₀ y).count) :=
  (u.fst.snd.quot (fixed_height u)).inc (.num 1)

theorem fixed_delta {i j : X → ℕ} (u : Fixed F v₀) (l : Fixed F i) (r : Fixed F j) :
    Fixed F (fun y => (v₀ y).delta (i y) (j y)) :=
  ((u.fst.fst.fst.fst.snd.snd.get r).get l).sub
    (Fixed.by_test (r.eq l) (.lit 1) (.lit 0))

theorem fixed_get {i j : X → ℕ} {r : X → Sheet F} (u : Fixed F v₀) (z : Fixed F r)
    (l : Fixed F i) (q : Fixed F j) :
    Fixed F (fun y => (v₀ y).get (r y) (i y) (j y)) :=
  (((z.snd.get (l.quot (fixed_height u))).get (l.rem (fixed_height u))).get (z.fst.get q))

def rate (σ : ℝ) (x : Tile F) := WideChoice.tariff σ x.height x.width

def labor (σ : ℝ) (x : Tile F) := (x.count:ℝ) * x.rate σ

theorem dense (x : ι → Tile F) (h : 0 < δ) :
    Dense F (9/4+δ) (fun i => (x i).height) (fun i => (x i).width) :=
  ⟨square_product F _ h,by linarith,fun _ => pos _,fun _ => bound _⟩

theorem rate_le (σ : ℝ) (x : Tile F) : x.rate σ ≤ x.labor σ :=
  le_mul_of_one_le_left (WideChoice.nonneg ..) (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem enough (σ : ℝ) (h : 2 ≤ σ) (x : Tile F) : 1 ≤ x.labor σ :=
  ((Nat.one_le_cast.mpr x.pos).trans (WideChoice.panel x.pos x.bound h).1).trans
    (rate_le _ _)

/-! Pay the factor extraction and dense multiplication from the same height and width as the computed batch. -/
theorem paid_batch (a : ι → Tile F × ℕ) (e : 0 < δ) :
    Paid F a (fun i => wide ((a i).1.piece (a i).2) (a i).1.width)
      (fun i => rate (9/4+δ) (a i).1) := by
  let h := dense (fun i => (a i).1) e
  have g : Budget (fun i => rate (9/4+δ) (a i).1) := h.limit
  let u := Fixed.var (F:=F) (X:=Tile F × ℕ)
  let v := Fixed.var (F:=F) (X:=((Tile F × ℕ) × ℕ) × ℕ)
  let x := v.fst.fst.fst
  let t := v.fst.fst.snd
  let l := v.fst.snd
  let r := v.snd
  let H := fixed_height u.fst
  let C := (fixed_keys u.fst).fst
  let W := fixed_width u.fst
  have left := H.payRect C
    ((x.snd.get ((t.times (fixed_height x)).inc l)).get ((fixed_keys x).snd.get r))
    a g (fun i => WideChoice.box (h.pos i) ((h.pos i).trans_le (h.box i)) h.gt.le
      le_rfl ((a i).1.less.trans (h.box i)))
  have right := C.payRect W
    (fixed_delta x ((fixed_cells x).snd.get r) ((fixed_keys x).snd.get l))
    a g (fun i => WideChoice.box (h.pos i) ((h.pos i).trans_le (h.box i)) h.gt.le
      (a i).1.less le_rfl)
  exact ((((H.paid a g).pair (C.paid a g)).pair (left.pair right)).pair (W.paid a g)).seq
    (WideChoice.multiply h.prod h.gt.le (fun i => (a i).1.piece (a i).2)
      (fun i => (a i).1.width) h.pos h.box (fun i => (a i).1.less))

theorem paid_sheet (a : ι → Tile F) (e : 0 < δ) :
    Paid F a (fun i => (a i).sheet) (fun i => labor (9/4+δ) (a i)) := by
  let h := dense a e
  have b : Budget (fun i => labor (9/4+δ) (a i)) :=
    fun _ => enough _ h.gt.le _
  let n := fun i => (a i).count
  let u := Fixed.var (F:=F) (X:=Tile F)
  have v (i) : ((a i).cells.1:ℝ) ≤ labor (9/4+δ) (a i) :=
    ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans
      (h.panel i).2.1).trans (rate_le _ _)
  refine (((fixed_cells u).paid a b).seq (paid_invert _ b v)).pair ?_
  refine Paid.tabulate (n:=n) (U:=fun i => rate (9/4+δ) (a i))
    (base:=fun _ => (fun _ _ => 0)) (f:=fun i j => wide ((a i).piece j) (a i).width)
    b h.limit 1 (fun _ => by rw [Nat.cast_one,one_mul];exact le_rfl)
    ((fixed_count u).paid a b) ((Fixed.lit 0).empty.empty.paid a b) ?_
  exact paid_batch (fun j : Tick n => (a j.1,j.2.val)) e

/-! For a tile of local width w and at most r extra keys, the cost is proportional to w times the global row budget raised to the exponent 5/4 plus the slack. -/
theorem block_mass (x : Tile F) : x.count * x.height ≤ x.total + x.height := by
  rw [count,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem plain_rate (e : 2 ≤ σ) (x : Tile F) (h : x.height ≤ r) (q : x.total ≤ r)
    (w : x.height ≤ x.cells.1 + 1) :
    x.labor σ ≤ 4 * (r:ℝ)^(σ-1) * ((x.cells.1:ℝ)+1) := by
  have g := (WideChoice.per_row e h (le_refl x.width)).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _ : WideChoice.unit σ r x.width ≤
      (r:ℝ)^(σ-2)*x.width) (by positivity))
  have m : (x.count:ℝ) * x.height ≤ 2 * (r:ℝ) := by
    exact_mod_cast (x.block_mass.trans (by omega : x.total + x.height ≤ 2*r))
  have y : (x.width:ℝ) ≤ 2*((x.cells.1:ℝ)+1) := by
    exact_mod_cast (show x.width ≤ 2*(x.cells.1+1) by unfold width;omega)
  have t : (r:ℝ)^(σ-1) = (r:ℝ) * (r:ℝ)^(σ-2) := by
    rw [show σ - 1 = 1 + (σ-2) by ring,Real.rpow_add (by exact_mod_cast (lt_of_lt_of_le x.pos h)),
      Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg x.count)).trans ?_
  rw [← mul_assoc,t]
  refine (mul_le_mul m (mul_le_mul_of_nonneg_left y (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  ring

end Tile
end

end NR53.Wedge.Spin.Deferred.Ledger
