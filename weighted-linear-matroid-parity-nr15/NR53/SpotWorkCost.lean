import NR53.SpotWorkData

/-! Locate the first record containing a given retained axis on a page. The right endpoint represents absence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs.Short
open Finset Nested Postorder Postorder.Split PartialMove Elim Branched
variable {F : Type} [Field F] [DecidableEq F]
  {x : Branched.Shrink F} {d : Table} {a b i j k m n o r t : ℕ} {s : Mem ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

section

def present (x : Branched.Shrink F) (d : Table) (k i o : ℕ) :=
  if decide (o < cut d k) then false else
  if decide (o < cut d (k+1)) then bit x o i else true

def start (x : Branched.Shrink F) (d : Table) (k i : ℕ) :=
  Bisect.boundary (present x d k i) x.count

def row (x : Branched.Shrink F) (d : Table) (k : ℕ) := tab 0 x.width (start x d k)
def grid (x : Branched.Shrink F) (d : Table) := tab (fun _ => 0) d.1 (row x d)

def place (d : Table) (a : Grid ℕ) (n k i j : ℕ) :=
  if k < d.1 then max (a k i) (a k j) else n

theorem grid_read (b : k < d.1) (e : i < x.width) :
    grid x d k i = start x d k i := by
  rw [grid,tab_in _ _ b,row,tab_in _ _ e]

namespace Sound
variable (v : Sound x d s)
include v

theorem start_value (b : k < d.1) (e : i < x.width) :
    start x d k i = max (cut d k) (Pages.sums x.order.1 (cut d (k+1)) i).1 := by
  have u : cut d (k+1) ≤ x.count := v.valid.blocks.upper b
  have l := (v.valid.blocks.step _ b).le
  have z := Pages.seen_by (x:=x.order.1) u (⟨i,e⟩ : Fin x.width)
  simp only at z
  apply Pages.Compressed.at_first (by omega)
  intro o
  simp only [present,decide_eq_true_eq]
  split
  next y => exact iff_of_false Bool.false_ne_true (by omega)
  split
  next y =>
    have t : cut d k ≤ o := by omega
    rw [← active (y.trans_le u) e,v.valid.present b t y e,max_le_iff,and_iff_right t]
  exact iff_of_true rfl (by omega)

theorem entrance (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1))
    (e : i < x.width) : bit x o i = true ↔ start x d k i ≤ o := by
  rw [v.start_value b e,← active (u.trans_le (v.valid.blocks.upper b)) e,
    v.valid.present b l u e,max_le_iff,and_iff_right l]

theorem place_value (k : ℕ) (e : i < x.width) (f : j < x.width) :
    place d (grid x d) x.count k i j = firstSlot (logbook x.order d) k i j := by
  by_cases b : k < d.1
  · simp only [place,firstSlot,logbook,b,↓reduceIte,grid_read b e,grid_read b f,
      v.start_value b e,v.start_value b f]
    omega
  simp only [place,firstSlot,logbook,b,↓reduceIte]
  rfl

end Sound

end

/-! Constant-time recovery of every partial column sum between the two ends of a run. -/
section

def segment (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) (k o i : ℕ) :=
  let q := position x s k i
  if q < cut d k then 0 else if q < o then coef x q i else 0

def net (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) (k o i : ℕ) : F :=
  if i = peak x d k then 0 else 0 - segment x d s k o i

def packed (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) (k i : ℕ) : F :=
  if i = peak x d k then 1 else segment x d s k (cut d (k+1)) i

namespace Sound
variable (v : Sound x d s)
include v

theorem segment_step (b : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1))
    (e : i < x.width) (a : i ≠ peak x d k) :
    segment x d s k (o+1) i = segment x d s k o i + coef x o i := by
  unfold segment
  by_cases h : position x s k i = o
  · simp [h,not_lt.mpr l]
  rw [v.off_peak b l u e a h,add_zero]
  have q : position x s k i < o+1 ↔ position x s k i < o := by omega
  simp only [q]

theorem segment_value (b : k < d.1) (l : cut d k ≤ o) (u : o ≤ cut d (k+1))
    (e : i < x.width) (a : i ≠ peak x d k) :
    (Pages.sums x.order.1 o i).2 - (Pages.sums x.order.1 (cut d k) i).2 =
    segment x d s k o i := by
  induction o,l using Nat.le_induction with
  | base => simp [segment];intro g h;exact (h.not_ge g).elim
  | succ o h ih =>
    have y : o < x.count := Nat.lt_of_succ_le (u.trans (v.valid.blocks.upper b))
    have r := Pages.at_next (x:=x.order.1) y (⟨i,e⟩ : Fin x.width)
    simp only at r
    rw [r,v.segment_step b h u e a,← ih (Nat.le_of_succ_le u)]
    simp only [sample y e]
    abel

theorem net_value (b : k < d.1) (l : cut d k ≤ o) (u : o ≤ cut d (k+1))
    (e : i < x.width) :
    net x d s k o i = gain (logbook x.order d) k o i := by
  simp only [gain,logbook,v.fixed_peak b,net]
  split
  · rfl
  next a => rw [← v.segment_value b l u e a];abel

theorem packed_value (b : k < d.1) (e : i < x.width) :
    packed x d s k i = vector (logbook x.order d) k i := by
  simp only [packed,vector,logbook,v.fixed_peak b]
  split
  · rfl
  next a => exact (v.segment_value b (v.valid.blocks.step _ b).le le_rfl e a).symm

end Sound

end

/-! Locate each original cell in the compressed contact output, retaining the base value for root contacts. -/
section

abbrev Small (F : Type) := (Issue F × Grid ℕ) × Grove.Page F × PartialMove.Pair F

def load (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) : Small F :=
  (((x,d,s),grid x d),Grove.page (fold x.order d).input,lines (fold x.order d))

def take (z : Small F) (k i j : ℕ) :=
  let x := z.1.1.1
  let d := z.1.1.2.1
  let s := z.1.1.2.2
  let o := place d z.1.2 x.count k i j
  let f := z.2.1.2.2.2 (Batch.tags z.2.1.1 k) i j
  (o,if k < d.1 then
      if decide (peak x d k < x.rows) then f + net x d s k o i * z.2.2.2 k j
      else f + z.2.2.1 k i * net x d s k o j
    else f)

def fetch (z : Small F) (i j : ℕ) := take z (Grove.tag z.2.1 i j) i j

namespace Sound
variable (v : Sound x d s)
include v

theorem color (b : k < d.1) :
    x.order.side (rankAt x.order d k) = decide (peak x d k < x.rows) := by
  have h := v.valid.placed b
  rw [v.fixed_peak b] at h ⊢
  exact tab_in false (fun i => decide (i < x.rows)) h

set_option maxHeartbeats 1200000 in
theorem same_take (a : i < x.rows) (b : j < x.width)
    (q : (fold x.order d).1.shape.First k i j) :
    take (load x d s) k i j = chooseCell (loadPage x.order d) k i j := by
  have y : i < x.width := a.trans_le v.valid.size
  let z := loadPage x.order d
  let o := firstSlot z.1 k i j
  let f := base z k i j
  have r : place d (grid x d) x.count k i j = o := v.place_value k y b
  change (place d (grid x d) x.count k i j,
    if k < d.1 then if decide (peak x d k < x.rows) then
      f + net x d s k (place d (grid x d) x.count k i j) i * z.2.2.2 k j else
      f + z.2.2.1 k i * net x d s k (place d (grid x d) x.count k i j) j else f) =
    (o,corrected z k o i j)
  rw [r,corrected]
  by_cases h : k < d.1
  · obtain ⟨l,u,_⟩ := v.valid.first_inside q h y b
    have g : net x d s k o i = gain z.1 k o i := v.net_value h l u.le y
    have w : net x d s k o j = gain z.1 k o j := v.net_value h l u.le b
    rw [g,w,← v.color h]
    rfl
  have e : ¬ k < z.1.1.2.1 := h
  rw [ite_eq_right h,ite_eq_right e]

theorem same_fetch (a : i < x.rows) (b : j < x.width) :
    fetch (load x d s) i j = pick (loadPage x.order d) i j := by
  obtain ⟨k,q⟩ := (fold x.order d).1.shape.exists_first i j
  change take (load x d s) (compressedAt (loadPage x.order d) i j) i j = _
  rw [pick,(v.valid.lookup a b q).1]
  exact v.same_take a b q

end Sound

end

/-! Straight-line scalar access to endpoints, translated pins and translated partial sums. -/
section
variable {X : Type} {z : X → Branched.Shrink F} {q : X → Table} {g : X → Mem ℕ}
  {u v l : X → ℕ}

theorem fix_point (b : Fixed F z) (y : Fixed F u) :
    Fixed F (fun j => point (z j) (u j)) :=
  b.fst.snd.snd.get (b.snd.snd.snd.fst.snd.get y).fst

theorem fix_peak (b : Fixed F z) (p : Fixed F q) (y : Fixed F u) :
    Fixed F (fun j => peak (z j) (q j) (u j)) := fix_point b (fixed_tip p y)

theorem fix_position (b : Fixed F z) (a : Fixed F g) (y : Fixed F u) (w : Fixed F v) :
    Fixed F (fun j => position (z j) (g j) (u j) (v j)) :=
  a.get ((y.times b.snd.snd.snd.fst.fst).inc (b.fst.snd.fst.get w))

theorem fix_segment (b : Fixed F z) (p : Fixed F q) (a : Fixed F g)
    (y : Fixed F u) (t : Fixed F l) (w : Fixed F v) :
    Fixed F (fun j => segment (z j) (q j) (g j) (u j) (l j) (v j)) := by
  have r := fix_position b a y w
  have m := (b.snd.snd.snd.snd.get r).get (b.fst.snd.fst.get w)
  exact (r.lt (p.snd.get y).snd).by_test (.lit 0) ((r.lt t).by_test m (.lit 0))

theorem fix_net (b : Fixed F z) (p : Fixed F q) (a : Fixed F g)
    (y : Fixed F u) (t : Fixed F l) (w : Fixed F v) :
    Fixed F (fun j => net (z j) (q j) (g j) (u j) (l j) (v j)) :=
  (w.eq (fix_peak b p y)).by_test (.lit 0) ((Fixed.lit 0).sub (fix_segment b p a y t w))

theorem fix_packed (b : Fixed F z) (p : Fixed F q) (a : Fixed F g)
    (y : Fixed F u) (w : Fixed F v) :
    Fixed F (fun j => packed (z j) (q j) (g j) (u j) (v j)) :=
  (w.eq (fix_peak b p y)).by_test (.lit 1)
    (fix_segment b p a y (p.snd.get (y.inc (.num 1))).snd w)

end

/-! The width-by-height deposit loop writes precisely the original uncompressed contact blocks. -/
section

def depositAt (z : Small F) (a : ℕ) (y : Mem (Grid F)) :=
  let t := z.1.1.1.width
  let i := a/t
  let j := a%t
  let p := fetch z i j
  store y p.1 (store (y p.1) i (store (y p.1 i) j p.2))

def fill (z : Small F) := scan (fun _ _ _ => 0) (depositAt z)
def finish (z : Small F) := fill z (z.1.1.1.rows*z.1.1.1.width)

theorem Sound.fill_eq (v : Sound x d s) (g : a ≤ x.rows*x.width) :
    fill (load x d s) a = write (loadPage x.order d) a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have p : 0 < x.width := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.mul_zero] at g;omega)
    have u := (Nat.div_lt_iff_lt_mul p).2 (show a < x.rows*x.width from g)
    have h := v.same_fetch u (Nat.mod_lt a p)
    rw [fill,scan,write,scan,depositAt,deposit]
    change store (fill (load x d s) a) (fetch (load x d s) (a/x.width) (a%x.width)).1
      (store (fill (load x d s) a (fetch (load x d s) (a/x.width) (a%x.width)).1) (a/x.width)
        (store (fill (load x d s) a (fetch (load x d s) (a/x.width) (a%x.width)).1 (a/x.width))
          (a%x.width) (fetch (load x d s) (a/x.width) (a%x.width)).2)) = _
    rw [h,ih (Nat.le_of_succ_le g)]
    rfl

theorem Sound.finish_eq (v : Sound x d s) :
    finish (load x d s) = build x.order d := v.fill_eq le_rfl

variable {X : Type} {z : X → Small F} {e f g : X → ℕ}

theorem size_fixed (w : Fixed F z) :
    Fixed F (fun j => (z j).1.1.1.width) := w.fst.fst.fst.fst.fst.fst

theorem take_fixed (w : Fixed F z) (k : Fixed F e) (i : Fixed F f) (j : Fixed F g) :
    Fixed F (fun l => take (z l) (e l) (f l) (g l)) := by
  have a := w.fst.fst.fst
  have d := w.fst.fst.snd.fst
  have u := w.fst.fst.snd.snd
  have c := w.fst.snd.get k
  have t := (k.lt d.fst).by_test (fixed_max (c.get i) (c.get j)) a.snd.snd.fst
  have p := w.snd.fst
  have l := p.fst.snd.snd.snd.fst.get k
  have r := ((p.snd.snd.snd.get l).get i).get j
  have h := (fix_peak a d k).lt a.fst.fst.snd
  have b := r.add ((fix_net a d u k t i).mul ((w.snd.snd.snd.get k).get j))
  have q := r.add (((w.snd.snd.fst.get k).get i).mul (fix_net a d u k t j))
  exact t.pair ((k.lt d.fst).by_test (h.branch b q) r)

end

/-! Each translated deposit includes the search for its compressed ancestor and the two incremental scalar corrections. -/
theorem pay_depositAt (v : ι → ((Small F × ℕ) × Mem (Grid F))) (b : Budget T)
    (d : ∀ i, ((v i).1.1.2.1.2.2.1:ℝ) ≤ T i) :
    Paid F v (fun i => depositAt (v i).1.1 (v i).1.2 (v i).2) T := by
  have x := Fixed.var (F:=F) (X:=((Small F × ℕ) × Mem (Grid F)))
  have y := Fixed.var (F:=F) (X:=((Small F × ℕ) × Mem (Grid F)) × ℕ)
  have z := y.fst.fst.fst
  have a := z.snd.fst
  have p := a.snd.fst.get y.snd
  have i := y.fst.fst.snd.quot (size_fixed z)
  have j := y.fst.fst.snd.rem (size_fixed z)
  have k := fixed_max (p.fst.get i) (p.snd.get j)
  have f := a.fst.snd.snd.snd.snd
  have r := ((f.fst.get k).get i).both ((f.snd.get k).get j)
  have u := x.fst.fst.snd.fst
  have e := u.fst.fst.fst.minimum u.snd.snd.fst (r.branch k a.fst.fst.fst) v b d
  have q := take_fixed z y.snd i j
  have l := y.fst.snd
  have o := l.get q.fst
  exact (Paid.input.pair e).thenFixed (l.put q.fst (o.put i ((o.get i).put j q.snd))) b

theorem pay_finish (v : ι → Issue F) (h : 2 ≤ σ) :
    Paid F (fun i => load (v i).1 (v i).2.1 (v i).2.2) (fun i => finish (load (v i).1 (v i).2.1 (v i).2.2))
      (fun i => bill σ (fold (v i).1.order (v i).2.1)) := by
  let w := fun i => fold (v i).1.order (v i).2.1
  let a := fun i => load (v i).1 (v i).2.1 (v i).2.2
  let l := fun i => (v i).1.rows*(v i).1.width
  let U := fun i => ((Batch.layers (w i).input):ℝ)
  have t : Budget U := fun _ => by simp [U,Batch.layers]
  have b : Budget (fun i => bill σ (w i)) := fun i => (budget w i).trans (area_bill _ h)
  have x := Fixed.var (F:=F) (X:=Small F)
  have c := x.fst.fst.fst.fst.fst.snd.times (size_fixed x)
  refine Paid.loop (n:=l) (s:=fun i => fill (a i)) b t 1 ?_ (c.paid a b)
    ((Fixed.lit 0).empty.empty.empty.paid a b) ?_
  · intro i
    simp only [l,U,bill,Batch.bound,Nat.cast_mul,Nat.cast_one,one_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul (Nat.cast_le.mpr (w i).rows) (Nat.cast_le.mpr (w i).wide)
      (by positivity) (by positivity)).trans (WideChoice.cover (w i).pos_size h)
  exact pay_depositAt (fun j : Tick l => ((a j.1,j.2.val),fill (a j.1) j.2.val))
    (fun j => t j.1) (fun _ => le_rfl)

/-! The small contact problem needs only one translated flag per run and a scalar query for each retained coordinate. -/
def emptyNote : Replace.Directive := (0,fun _ => 0,0,0,fun _ => false)

def selected (x : Branched.Shrink F) (d : Table) :=
  tab emptyNote d.1 fun k => x.entries (tip d k)

def trimmed (x : Branched.Shrink F) (d : Table) : Branched.Shrink F :=
  (x.1,x.2.1,d.1,(x.2.2.2.1.1,selected x d),x.2.2.2.2)

def reform (x : Branched.Shrink F) (d : Table) (s : Mem ℕ) : Work F :=
  let w := (trimmed x d).order
  (((d.1,w.1.1.2.1,rectangle d.1 x.width (packed x d s)),w.1.2),w.2)

theorem trim_note (h : k < d.1) :
    (trimmed x d).note k = x.note (tip d k) := by
  have t : (trimmed x d).entries k = x.entries (tip d k) := tab_in emptyNote (fun i => x.entries (tip d i)) h
  rw [Branched.Shrink.note,t];rfl

theorem Sound.trim_flags (v : Sound x d s) :
    (trimmed x d).order.flags = (fold x.order d).flags := by
  funext k
  by_cases b : k < d.1
  · rw [flag (x:=trimmed x d) b,trim_note b,flags b,flag (v.valid.blocks.room b)]
  change tab emptyNote d.1 (trimmed x d).note k =
    tab emptyNote d.1 (fun k => x.order.flags (tip d k)) k
  rw [tab_out _ _ (le_of_not_gt b),tab_out _ _ (le_of_not_gt b)]

theorem Sound.reform_eq (v : Sound x d s) : reform x d s = fold x.order d := by
  have t : rectangle d.1 x.width (packed x d s) =
      rectangle d.1 x.width (vector (logbook x.order d)) := by
    funext k i
    by_cases b : k < d.1
    · by_cases e : i < x.width
      · rw [rectangle_in _ b e,rectangle_in _ b e,v.packed_value b e]
      simp only [rectangle,tab_in _ _ b,tab_out _ _ (le_of_not_gt e)]
    simp only [rectangle,tab_out _ _ (le_of_not_gt b)]
  have p := congrArg₂ (fun a l => (((d.1,(x.width,a),l),x.order.1.2),x.order.2))
    v.trim_flags t
  exact p

def trimTime (x : Branched.Shrink F) (d : Table) := (trimmed x d).cost

theorem trim_bound (x : Branched.Shrink F) (d : Table) : trimTime x d ≤ area (fold x.order d) := by
  change ((x.rows:ℝ)+d.1+1)*(x.width+1:ℝ) ≤
    (↑(x.rows+d.1+1):ℝ)*(↑(x.width+(x.rows+d.1+1)):ℝ)
  push_cast
  gcongr
  linarith [Nat.cast_nonneg (α:=ℝ) x.rows,Nat.cast_nonneg (α:=ℝ) d.1]

/-! Produce exactly the sampled job without paying for the translated tape of the original length. -/
theorem trim_pay (q : ι → Issue F) :
    Paid F q (fun i => trimmed (q i).1 (q i).2.1)
      (fun i => trimTime (q i).1 (q i).2.1) := by
  let Y := fun i => trimmed (q i).1 (q i).2.1
  have b := Branched.Shrink.budget Y
  have u := Fixed.var (F:=F) (X:=Issue F)
  have a := Fixed.var (F:=F) (X:=Issue F × ℕ)
  have l := a.fst.fst.snd.snd.snd.fst.snd.get (fixed_tip a.fst.snd.fst a.snd)
  have r := u.snd.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))) l q b
    (fun i => (Branched.Shrink.sizes (Y i)).2.2.1)
  have t := u.paid q b
  exact t.fst.fst.pair (t.fst.snd.fst.pair (t.snd.fst.fst.pair
    ((t.fst.snd.snd.snd.fst.fst.pair r).pair t.fst.snd.snd.snd.snd)))

theorem pay_reform (q : ι → Issue F) :
    Paid F q (fun i => reform (q i).1 (q i).2.1 (q i).2.2)
      (fun i => trimTime (q i).1 (q i).2.1) := by
  let Y := fun i => trimmed (q i).1 (q i).2.1
  have b := Branched.Shrink.budget Y
  have u := Fixed.var (F:=F) (X:=Issue F)
  have a := Fixed.var (F:=F) (X:=(Issue F × ℕ) × ℕ)
  have p := a.fst.fst
  have f := fix_packed p.fst p.snd.fst p.snd.snd a.fst.snd a.snd
  have r := u.snd.fst.fst.payRect u.fst.fst.fst.fst f q b (fun i => by
    have h := (Branched.Shrink.sizes (Y i)).2.2
    refine ⟨h.1,(le_add_of_nonneg_right zero_le_one).trans h.2.1,?_⟩
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans h.2.2.2)
  have t := (trim_pay q).seq (Branched.Shrink.pay_order Y)
  exact ((t.fst.fst.fst.pair (t.fst.fst.snd.fst.pair r)).pair t.fst.snd).pair t.snd

theorem pay_fold (q : ι → Issue F) (g : ∀ i, Sound (q i).1 (q i).2.1 (q i).2.2) :
    Paid F q (fun i => fold (q i).1.order (q i).2.1)
      (fun i => area (fold (q i).1.order (q i).2.1)) :=
  ((pay_reform q).congr (fun i => (g i).reform_eq)).mono (fun _ => trim_bound _ _)

/-! Compute all suffix endpoints by charged binary searches on individual membership bits. -/
abbrev Search (F : Type) := ((Branched.Shrink F × Table) × ℕ) × ℕ

def seek (x : Branched.Shrink F) : ℝ := logFactor x.count
def rowTime (x : Branched.Shrink F) := ((x.width:ℝ)+1)*seek x
def gridTime (x : Branched.Shrink F) (d : Table) := ((d.1:ℝ)+1)*rowTime x

theorem seek_pos (x : Branched.Shrink F) : 1 ≤ seek x := by
  unfold seek;exact_mod_cast logFactor_pos _

theorem row_pos (x : Branched.Shrink F) : 1 ≤ rowTime x :=
  one_le_mul_of_one_le_of_one_le (by simp) (seek_pos _)

theorem grid_pos (x : Branched.Shrink F) (d : Table) : 1 ≤ gridTime x d :=
  one_le_mul_of_one_le_of_one_le (by simp) (row_pos _)

theorem paid_start (a : ι → Search F) :
    Paid F a (fun j => start (a j).1.1.1 (a j).1.1.2 (a j).1.2 (a j).2)
      (fun j => seek (a j).1.1.1) := by
  have y := Fixed.var (F:=F) (X:=Search F × ℕ)
  have f := y.fst.fst.fst.fst
  have d := y.fst.fst.fst.snd.snd
  have k := y.fst.fst.snd
  have g := (f.snd.snd.snd.fst.snd.get y.snd).snd.snd.snd.snd
  have l := f.fst.snd.fst.get y.fst.snd
  have r := (y.snd.lt (d.get k).snd).branch (.bit false)
    ((y.snd.lt (d.get (k.inc (.num 1))).snd).branch (g.get l) (.bit true))
  have u := Fixed.var (F:=F) (X:=Search F)
  have t := Bisect.paid (a:=a) (f:=fun j => present (a j).1.1.1 (a j).1.1.2 (a j).1.2 (a j).2)
    (T:=fun _ => 1) (fun _ => le_rfl) u.fst.fst.fst.snd.snd.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at t
  exact t

theorem paid_row (a : ι → (Branched.Shrink F × Table) × ℕ) :
    Paid F a (fun j => row (a j).1.1 (a j).1.2 (a j).2) (fun j => rowTime (a j).1.1) := by
  have g : Budget (fun j => rowTime (a j).1.1) := fun _ => row_pos _
  have u := Fixed.var (F:=F) (X:=(Branched.Shrink F × Table) × ℕ)
  exact Paid.tabulate (n:=fun j => (a j).1.1.width) (base:=fun _ => 0)
    (f:=fun j => start (a j).1.1 (a j).1.2 (a j).2) (U:=fun j => seek (a j).1.1) g
    (fun _ => seek_pos _) 1 (fun j => by
      rw [Nat.cast_one,one_mul,rowTime]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (seek_pos _)))
    (u.fst.fst.fst.fst.fst.paid a g) ((Fixed.num 0).paid a g) (paid_start _)

theorem paid_grid (a : ι → Branched.Shrink F × Table) :
    Paid F a (fun j => grid (a j).1 (a j).2) (fun j => gridTime (a j).1 (a j).2) := by
  have g : Budget (fun j => gridTime (a j).1 (a j).2) := fun _ => grid_pos _ _
  have u := Fixed.var (F:=F) (X:=Branched.Shrink F × Table)
  exact Paid.tabulate (n:=fun j => (a j).2.1) (base:=fun _ _ => 0)
    (f:=fun j => row (a j).1 (a j).2) (U:=fun j => rowTime (a j).1) g
    (fun _ => row_pos _) 1 (fun j => by
      rw [Nat.cast_one,one_mul,gridTime]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (row_pos _)))
    (u.snd.fst.paid a g) ((Fixed.num 0).empty.paid a g) (paid_row _)

/-! One deterministic program from the restricted packet and its directory to every contact block. The original number of records enters only through its logarithm. -/
def cost (σ : ℝ) (x : Branched.Shrink F) (d : Table) :=
  gridTime x d + bill σ (fold x.order d)

theorem pay_blocks (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ)
    (v : ι → Issue F) (g : ∀ i, Sound (v i).1 (v i).2.1 (v i).2.2) :
    Paid F v (fun i => build (v i).1.order (v i).2.1)
      (fun i => cost σ (v i).1 (v i).2.1) := by
  let w := fun i => fold (v i).1.order (v i).2.1
  let T := fun i => cost σ (v i).1 (v i).2.1
  have r (i) : bill σ (w i) ≤ T i := le_add_of_nonneg_left (zero_le_one.trans (grid_pos ..))
  have l (i) : gridTime (v i).1 (v i).2.1 ≤ T i := le_add_of_nonneg_right
    (zero_le_one.trans ((budget w i).trans (area_bill _ h.le)))
  have e := Paid.input (F:=F) (a:=v) (T:=T)
  have f := (e.fst.pair e.snd.fst).seq ((paid_grid _).mono l)
  have y := (pay_fold v g).mono (fun i => (area_bill _ h.le).trans (r i))
  have p := y.seq ((pay_view_lines P h w).mono r)
  exact ((e.pair f).pair p).seq (((pay_finish v h.le).congr
    (fun i => (g i).finish_eq)).mono r)

end NR53.Contacts.Remap.Runs.Short
