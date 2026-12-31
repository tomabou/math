import NR53.Bundle
import NR53.GridCost

/-! The projection is applied to all real and private columns at once.
We then gather exactly the retained coordinates, including singleton
prices and the incidence row of every cut. -/
set_option autoImplicit false
namespace NR53.Bundle
section
open Matrix Finset CrossInverse Phase Elim
variable {F : Type} [Field F] [DecidableEq F] (x : Bundle F)

def k := x.tailIds.1
def z := projection x.m x.mandatory x.equalities x.pseudo
def product := wide ((x.m,x.m),x.z,x.2.1) x.t

def oldRow (r h k : ℕ) (a b : Mem ℕ) (i : ℕ) :=
  if i < r+k then a i else r+h+b (i-(r+k))

def oldCol (p : ℕ) (b : Mem ℕ) (i : ℕ) :=
  if i < 2*p then i else 2*(p+b (i/2-p))+i%2

def rid := oldRow x.r x.h x.k x.headIds.2 x.tailIds.2
def cid := oldCol x.p x.tailIds.2

def collect : Bundle F :=
  ((x.r,x.p,x.k),
    rectangle (x.r+x.k+x.k) (2*(x.p+x.k)) (fun i j => x.product (x.rid i) (x.cid j)),
    x.2.2.1,tab 0 (x.r+x.k+x.k) (fun i => x.2.2.2.1 (x.rid i)),
    tab (fun _ => false) x.2.2.1 (fun j =>
      tab false (x.r+x.k+x.k) (fun i => x.2.2.2.2.1 j (x.rid i))),x.2.2.2.2.2)

theorem product_spec (loc : x.d.located (Neat.required x.a)) :
    asMat x.m (x.p+x.h) x.product = x.d.project (Neat.required x.a) x.inverse * x.a := by
  have z : block x.m x.m x.z = x.d.project (Neat.required x.a) x.inverse := by
    rw [← x.mandatory_spec] at *
    apply projection_spec loc
    rw [x.mandatory_spec]
    exact x.pseudo_spec
  rw [← z]
  ext i j
  rcases j with ⟨j,b⟩
  have le : 2*j.val+leg b < x.t := by unfold t leg; split <;> omega
  change rectangle x.m x.t (dot x.z x.2.1 x.m) i.val (2*j.val+leg b) = _
  rw [rectangle_in _ i.isLt le]
  rfl

variable {f : Fin (x.r+x.k) → Fin (x.r+x.h)} {g : Fin x.k → Fin x.h}

theorem rid_spec (a : ∀ i, (f i).val = x.headIds.2 i.val)
    (b : ∀ j, (g j).val = x.tailIds.2 j.val) (i : Fin (x.r+x.k+x.k)) :
    x.rid i.val = (glue f g i).val := by
  induction i using Fin.addCases with
  | left i => simp [rid,oldRow,a,i.isLt]
  | right j => simp [rid,oldRow,b]

theorem cid_spec (b : ∀ j, (g j).val = x.tailIds.2 j.val)
    (i : Fin (x.p+x.k)) (l : Bool) :
    x.cid (2*i.val+leg l) = 2*(glue (id : Fin x.p → Fin x.p) g i).val + leg l := by
  induction i using Fin.addCases with
  | left i =>
    simp only [cid,oldCol,Fin.val_castAdd,glue_left,id_eq]
    rw [ite_eq_left (by unfold leg; split <;> omega)]
  | right i =>
    simp only [cid,oldCol,Fin.val_natAdd,glue_right,b]
    rw [ite_eq_right (by unfold leg; split <;> omega),
      show (2*(x.p+i.val)+leg l)/2-x.p = i.val by unfold leg; split <;> omega,
      show (2*(x.p+i.val)+leg l)%2 = leg l by unfold leg; split <;> omega]

theorem matrix_spec (q : Sweep x.a x.d x.inverse f g)
    (a : ∀ i, (f i).val = x.headIds.2 i.val) (b : ∀ j, (g j).val = x.tailIds.2 j.val) :
    x.collect.a = swept x.a x.d x.inverse f g := by
  change asMat (x.r+x.k+x.k) (x.p+x.k) (rectangle _ _ _) = _
  rw [swept,← x.product_spec q.loc]
  ext i j
  rcases j with ⟨j,l⟩
  have le : 2*j.val+leg l < 2*(x.p+x.k) := by unfold leg; split <;> omega
  simp only [asMat,of_apply,submatrix_apply,rectangle_in _ i.isLt le,
    x.rid_spec a b,x.cid_spec b]

theorem tree_spec (a : ∀ i, (f i).val = x.headIds.2 i.val)
    (b : ∀ j, (g j).val = x.tailIds.2 j.val) :
    x.collect.d = x.d.reindex (glue f g) := by
  change readTree (x.r+x.k+x.k) (x.2.2.1,_,_,x.2.2.2.2.2) = _
  simp only [d,readTree,Prices.reindex,Function.comp_def]
  congr 1
  · funext i; simp [x.rid_spec a b]
  · funext j
    ext i
    simp [x.rid_spec a b]

end

/-! Compilation of the index selection and wide projection. -/
section
open Phase Elim

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → Bundle F} {s : ℝ}

noncomputable def time (s : ℝ) (x : I → Bundle F) :=
  bill s (fun i => (x i).m) (fun i => (x i).t)

theorem fixed_m : Fixed F (fun x : Bundle F => x.m) := by
  have u := Fixed.var (F := F) (X := Bundle F)
  exact (u.fst.fst.inc u.fst.snd.snd).inc u.fst.snd.snd

theorem fixed_t : Fixed F (fun x : Bundle F => x.t) := by
  have u := Fixed.var (F := F) (X := Bundle F)
  exact (Fixed.num 2).times (u.fst.snd.fst.inc u.fst.snd.snd)

variable (d : Dense F s (fun i => (x i).m) (fun i => (x i).t))
include d

theorem paid_mandatory : Paid F x (fun i => (x i).mandatory) (time s x) := by
  have z := Fixed.var (F := F) (X := (Bundle F × ℕ) × ℕ)
  have q := z.fst.fst.fst
  have m := q.fst.inc q.snd.snd
  have j := (Fixed.num 2).times (q.snd.fst.inc (z.snd.dec m))
  have val := Fixed.by_test (z.snd.lt m) (.lit 0) ((z.fst.fst.snd.fst.get z.fst.snd).get j)
  exact fixed_m.payRect fixed_m val x d.budget d.square

theorem paid_equalities : Paid F x (fun i => (x i).equalities) (time s x) :=
  paid_face d (fixed_m.paid x d.budget) (paid_mandatory d) Paid.input.snd.snd.snd.fst

theorem paid_pseudo : Paid F x (fun i => (x i).pseudo) (time s x) :=
  paid_cross d (fixed_m.paid x d.budget) (paid_equalities d)

theorem paid_product : Paid F x (fun i => (x i).product) (time s x) := by
  have n := fixed_m.paid x d.budget
  have R := paid_projection d n (paid_mandatory d) (paid_equalities d) (paid_pseudo d)
  have arg := ((n.pair n).pair (R.pair Paid.input.snd.fst)).pair (fixed_t.paid x d.budget)
  exact arg.seq (d.prod.wide d.gt.le _ _ d.pos d.box (fun _ => le_rfl) (fun _ => le_rfl))

theorem paid_indices :
    Paid F x (fun i => ((x i).headIds,(x i).tailIds)) (time s x) := by
  have n := fixed_m.paid x d.budget
  have a := d.product n (paid_equalities d) (paid_pseudo d)
  have b := d.product n (paid_pseudo d) (paid_equalities d)
  have inp := Paid.input (F := F) (a := x) (T := time s x)
  have arg := (inp.fst.pair (a.pair b))
  let X := (ℕ × ℕ × ℕ) × Grid F × Grid F
  have q := Fixed.var (F := F) (X := X)
  have z := Fixed.var (F := F) (X := X × ℕ)
  have m := q.fst.fst.inc q.fst.snd.snd
  have val {j : X × ℕ → ℕ} (hj : Fixed F j) :
      Fixed F (fun z : X × ℕ => survives z.1.2.1 z.1.2.2 (j z)) :=
    ((z.fst.snd.fst.get hj).get hj).isZero.both ((z.fst.snd.snd.get hj).get hj).isZero
  have lo := m.enumerate (val z.snd) (fun i =>
    ((x i).1,mm (x i).m (x i).equalities (x i).pseudo,mm (x i).m (x i).pseudo (x i).equalities)) d.budget
    (fun i => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (d.square i).1)
  have hi := q.fst.snd.snd.enumerate (val ((z.fst.seq m).inc z.snd)) (fun i =>
    ((x i).1,mm (x i).m (x i).equalities (x i).pseudo,mm (x i).m (x i).pseudo (x i).equalities)) d.budget
    (fun i => (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (d.square i).1)
  exact arg.seq (lo.pair hi)

end

/-! Include all coordinate and cut array writes. The global row bound
includes the number of available edge slots, even when inactive. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {x : I → Bundle F} {s : ℝ}

def cap (x : Bundle F) := x.m + x.2.2.1 + 1
def span (x : Bundle F) := x.t + x.2.2.1 + 1
noncomputable def rate (s : ℝ) (x : Bundle F) := wideTime s x.cap x.span

theorem row_fixed {r h k i : X → ℕ} {f g : X → Mem ℕ}
    (a : Fixed F r) (b : Fixed F h) (c : Fixed F k) (d : Fixed F f)
    (e : Fixed F g) (t : Fixed F i) :
    Fixed F (fun x => oldRow (r x) (h x) (k x) (f x) (g x) (i x)) :=
  Fixed.by_test (t.lt (a.inc c)) (d.get t) ((a.inc b).inc (e.get (t.dec (a.inc c))))

theorem col_fixed {p i : X → ℕ} {g : X → Mem ℕ}
    (a : Fixed F p) (b : Fixed F g) (t : Fixed F i) :
    Fixed F (fun x => oldCol (p x) (g x) (i x)) :=
  Fixed.by_test (t.lt ((Fixed.num 2).times a)) t
    (((Fixed.num 2).times (a.inc (b.get ((t.quot (.num 2)).dec a)))).inc (t.rem (.num 2)))

omit [Field F] [DecidableEq F] in
theorem rate_cover (x : Bundle F) (s : ℝ) (hs : 2 ≤ s) : (x.cap:ℝ)*x.span ≤ rate s x :=
  wide_cover (Nat.succ_pos _) hs

omit [Field F] [DecidableEq F] in
theorem rate_box (x : Bundle F) (hs : 2 ≤ s) {n u : ℕ} (a : n ≤ x.cap) (b : u ≤ x.span) :
    (n:ℝ) ≤ rate s x ∧ (u:ℝ) ≤ rate s x ∧ (n:ℝ)*u ≤ rate s x :=
  box_le (Nat.succ_pos _) (Nat.succ_pos _) a b (x.rate_cover _ hs)

omit [Field F] [DecidableEq F] in
theorem rate_mono (x : Bundle F) (hs : 2 ≤ s) :
    wideTime s x.m x.t ≤ rate s x :=
  (wide_mono (show x.m ≤ x.cap by unfold cap; omega) hs).trans
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show x.t ≤ x.span by unfold span; omega)) (by positivity))

abbrev Temp (F : Type) := Bundle F × (Ids × Ids) × Grid F

theorem paid_collect (d : Dense F s (fun i => (x i).m) (fun i => (x i).t))
    (shrink : ∀ i, (x i).k ≤ (x i).h) :
    Paid F x (fun i => (x i).collect) (fun i => rate s (x i)) := by
  let y := fun i => (x i,((x i).headIds,(x i).tailIds),(x i).product)
  have le (i) : time s x i ≤ rate s (x i) := rate_mono _ d.gt.le
  have ht := d.budget.grow le
  have p : Paid F x y (fun i => rate s (x i)) :=
    (Paid.input.pair ((paid_indices d).pair (paid_product d))).mono le
  have u := Fixed.var (F := F) (X := Temp F)
  have w := Fixed.var (F := F) (X := Temp F × ℕ)
  have z := Fixed.var (F := F) (X := (Temp F × ℕ) × ℕ)
  have R := u.fst.fst
  have k := u.snd.fst.snd.fst
  have m := (R.fst.inc k).inc k
  have t := (Fixed.num 2).times (R.snd.fst.inc k)
  have e := u.fst.snd.snd.fst
  have i := z.fst.fst
  have j := z.fst.snd
  have row := row_fixed (w.fst.seq R.fst) (w.fst.seq R.snd.snd) (w.fst.seq k)
    w.fst.snd.fst.fst.snd w.fst.snd.fst.snd.snd w.snd
  have col := col_fixed i.fst.fst.snd.fst i.snd.fst.snd.snd z.snd
  have entry := (i.snd.snd.get (z.fst.seq row)).get col
  have mat := m.payRect t entry y ht (fun j =>
    rate_box (x j) d.gt.le
      (show (x j).r+(x j).k+(x j).k ≤ (x j).cap by
        have := shrink j; unfold cap Bundle.m; omega)
      (show 2*((x j).p+(x j).k) ≤ (x j).span by
        have := shrink j; unfold span Bundle.t; omega))
  have price := m.payTab (.int 0) (w.fst.fst.snd.snd.snd.fst.get row) y ht
    (fun j => (rate_box (x j) d.gt.le
      (show (x j).r+(x j).k+(x j).k ≤ (x j).cap by
        have := shrink j; unfold cap Bundle.m; omega) le_rfl).1)
  have cuts := e.grid m (.bit false)
    ((i.fst.snd.snd.snd.snd.fst.get j).get ((i.pair z.snd).seq row)) y ht
    (fun j => rate_box (x j) d.gt.le
      (show (x j).2.2.1 ≤ (x j).cap by unfold cap; omega)
      (show (x j).r+(x j).k+(x j).k ≤ (x j).span by
        have := shrink j; have h := d.box j; unfold span; unfold Bundle.m at h; omega))
  have v := Paid.input (F := F) (a := y) (T := fun i => rate s (x i))
  have tree := v.fst.snd.snd
  exact p.seq (((R.fst.pair (R.snd.fst.pair k)).paid y ht).pair
    (mat.pair (tree.fst.pair (price.pair (cuts.pair tree.snd.snd.snd)))))

end

end

end NR53.Bundle
