import NR15.Canvas.Grants
import NR15.Root.MdFast

/-! Materialize every chain with more selected coordinates than slots.
A thin chain uses its sparse row query. The one threshold used in the
code, three times the actual chain length, is read directly from the chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid.Dense

open NR53 NR53.Nested NR53.Nested.Grove Finset
open NR15.Canvas (Short Lookup)
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ} {H : ι → ℕ}


abbrev Entry (F : Type) := Canvas.Entry F × Bool × Grid F
def blank (F : Type) [Field F] : Entry F := (Canvas.blank F,false,fun _ _ => 0)
def result (x : Book F) (k : ℕ) : Bool × Grid F :=
  if 3*k < x.d then (true,x.result) else (false,fun _ _ => 0)
def emit (b : Strip) (C G : Grid F) : Entry F :=
  (Canvas.emit b C G,result (b.book C G) b.len)
def bonus (s : ℝ) (b : Strip) :=
  if 3*b.len < b.d then wideTime s b.d b.size else 0
def price (s : ℝ) (b : Strip) := Canvas.price s b + bonus s b

theorem bonus_ge (s : ℝ) (b : Strip) : 0 ≤ bonus s b := by
  unfold bonus wideTime
  split <;> positivity

theorem small (s : ℝ) (b : Strip) : Canvas.price s b ≤ price s b :=
  le_add_of_nonneg_right (bonus_ge s b)

theorem use_result (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : ι → Book F) (k : ι → ℕ) (e : Budget T)
    (u : ∀ i, (x i).d ≤ (x i).width)
    (a : ∀ i, 3*k i < (x i).d → wideTime s (x i).d (x i).width ≤ T i) :
    Paid F (fun i => (x i,k i)) (fun i => result (x i) (k i)) T := by
  have m : Fixed F (fun z : Book F × ℕ => decide (3*z.2 < z.1.d)) := by circuit
  apply Paid.test (p:=fun i => 3*k i < (x i).d) e (m.paid _ e)
  · let I := {i // 3*k i < (x i).d}
    have b : Budget (fun i : I => T i) := fun i => e i
    have r := Book.paid P hs (fun i : I => x i)
      (fun i => (Nat.zero_le _).trans_lt i.property) (fun i => u i)
    have q : Paid F (fun i : I => (x i,k i)) (fun i => (x i).result) (fun i => T i) :=
      Paid.input.fst.seq (r.mono fun i => (WideChoice.use_plain ..).trans (a i i.property))
    exact (((Fixed.bit true).paid _ b).pair q).congr (fun i => (ite_eq_left i.property).symm)
  · have b := e.pull (Subtype.val : {i // ¬3*k i < (x i).d} → ι)
    exact (((Fixed.bit false).pair (Fixed.lit 0).empty.empty).paid _ b).congr
      (fun i => (ite_eq_right i.property).symm)

theorem pay_emit (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Strip.Request F) (a : ∀ i, 0 < (z i).1.len) :
    Paid F z (fun i => emit (z i).1 (z i).2.1 (z i).2.2)
      (fun i => price s (z i).1) := by
  let y := fun i => (z i).1.book (z i).2.1 (z i).2.2
  let T := fun i => price s (z i).1
  have m (i) : (z i).1.load ≤ T i := (Canvas.flat ..).trans (small ..)
  have v : Budget T := fun i => (Strip.enough (fun i => (z i).1) i).trans (m i)
  have w : Paid F z (fun i => (y i,(z i).1.len)) T :=
    ((Strip.paid_book z).mono m).pair Paid.input.fst.fst.snd.fst
  have d (i) (_ : 3*(z i).1.len < (y i).d) : wideTime s (y i).d (y i).width ≤ T i := by
    apply le_trans (b:=bonus s (z i).1) _ _
    · exact (ite_eq_left ‹_›).symm.le
    exact le_add_of_nonneg_left (zero_le_one.trans
      ((Strip.enough (fun i => (z i).1) i).trans (Canvas.flat ..)))
  exact ((Canvas.pay_emit P hs z a).mono (fun _ => small ..)).pair
    (w.seq (use_result P hs y _ v (fun i => (z i).1.small) d))

def fill (w : Grove) (C G : Grid F) :=
  scan (fun _ => blank F)
    (fun t a => store a (w.roots.2 t) (emit (w.piece t) C G))

theorem filled (a : t < n) (b : n ≤ w.roots.1) :
    fill w C G n (w.roots.2 t) = emit (w.piece t) C G := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (fill w C G n) (w.roots.2 n) (emit (w.piece n) C G) _ = _
    by_cases u : t = n
    · rw [u,store_same]
    · rw [store_other _ _ (fun h => u (root_inj (a.trans_le b) b h)),ih (by omega) (by omega)]

abbrev Panel (F : Type) := Grove.Loaded F × Mem (Entry F)
def here (y : Panel F) (i : ℕ) := y.2 (y.1.2.1 i)
def aim (y : Panel F) (i j : ℕ) : Lookup F := ((here y i).1.2,Canvas.address (here y i).1 i,j)
def take (y : Panel F) (i j : ℕ) :=
  if y.1.1.1.mask i j then
    if (here y i).2.1 then (here y i).2.2 (aim y i j).2.1 j
    else Canvas.val (aim y i j).1 (aim y i j).2.1 j
  else 0
def placed (y : Grove.Request F) : Panel F :=
  (load y,fill y.1 y.2.1 y.2.2 y.1.roots.1)
def output (y : Panel F) :=
  rectangle y.1.1.1.count y.1.1.1.width (take y)

theorem here_eq (a : i < w.count) (v : t < w.roots.1) (b : w.roots.2 t = w.tops i) :
    here (placed (w,C,G)) i = emit (w.piece t) C G := by
  change fill w C G _ (w.tops i) = _
  rw [← b,filled v le_rfl]



theorem cap (d : Short w h) (a : i < w.count)
    (small : (here (placed (w,C,G)) i).2.1 ≠ true) :
    (here (placed (w,C,G)) i).1.2.1.d ≤ 3*h := by
  obtain ⟨t,v,b⟩ := d.toSound.listed a
  rw [here_eq a v b] at small ⊢
  have e : (w.piece t).d ≤ 3*(w.piece t).len := by
    by_contra! p
    exact small (congrArg Prod.fst (ite_eq_left p))
  exact e.trans (Nat.mul_le_mul_left _ (d.length v))

theorem take_eq (d : w.Sound) (a : i < w.count) (y : j < w.width) :
    take (placed (w,C,G)) i j = if w.mask i j then w.answers C G i j else 0 := by
  obtain ⟨t,l,h⟩ := d.listed a
  obtain ⟨r,u,p⟩ := occurs a
  rw [← h] at u p
  change (w.piece t).slot r = i at p
  unfold take aim
  rw [here_eq a l h,← p]
  have q : j < ((w.piece t).book C G).width := y.trans_le (w.piece t).width_le
  simp only [emit,Canvas.index_eq u,answer_at l u,Strip.serve,tab_in _ _ u]
  by_cases e : 3*(w.piece t).len < ((w.piece t).book C G).d
  · simp only [result,e,ite_true];rfl
  · simp only [result,e,ite_false,Bool.false_eq_true]
    exact congrArg (fun v => if w.mask ((w.piece t).slot r) j then v else 0)
      (Canvas.val_eq (x:=(w.piece t).book C G) (Strip.loc_lt u) q)

def pieceCost (s : ℝ) (w : Grove) (t : ℕ) := price s (w.piece t) + (w.count+1:ℝ)
def totalCost (s : ℝ) (w : Grove) (h : ℕ) :=
  Canvas.solveCost w h s + ∑ t ∈ range w.roots.1, bonus s (w.piece t)

theorem total (d : Short w h) (a : 2 ≤ s) :
    ∑ t ∈ range w.roots.1, pieceCost s w t ≤ totalCost s w h := by
  refine le_trans ?_ (add_le_add (Canvas.total d a) le_rfl)
  rw [← sum_add_distrib]
  exact sum_le_sum fun t _ => by unfold pieceCost price Canvas.pieceCost; exact (add_right_comm _ _ _).le

theorem floor (s : ℝ) (w : Grove) (h : ℕ) : w.overhead ≤ totalCost s w h :=
  (Canvas.small ..).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => bonus_ge ..))

theorem piece_min (s : ℝ) (w : Grove) (t : ℕ) : (w.count:ℝ)+1 ≤ pieceCost s w t :=
  (Canvas.piece_min ..).trans (add_le_add (small ..) le_rfl)

theorem paid_piece (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (t : ι → ℕ) (g : ∀ i, t i < (z i).1.roots.1) :
    Paid F (fun i => (load (z i),t i))
      (fun i => emit ((z i).1.piece (t i)) (z i).2.1 (z i).2.2)
      (fun i => pieceCost s (z i).1 (t i)) := by
  have a := fun i => piece_min s (z i).1 (t i)
  have b : Budget (fun i => pieceCost s (z i).1 (t i)) :=
    fun i => (le_add_of_nonneg_left (by positivity)).trans (a i)
  exact (paid_call z t b (fun i => (le_add_of_nonneg_right zero_le_one).trans (a i))).seq
    ((pay_emit P hs (fun i => call (z i) (t i)) (fun i => nonempty (g i))).mono
      fun i => le_add_of_nonneg_right (by positivity))


theorem pay_fill (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (g : ∀ i, Short (z i).1 (H i)) :
    Paid F (fun i => load (z i)) (fun i => fill (z i).1 (z i).2.1 (z i).2.2 (z i).1.roots.1)
      (fun i => totalCost s (z i).1 (H i)) := by
  let n := fun i => (z i).1.roots.1
  let h := fun i => fill (z i).1 (z i).2.1 (z i).2.2
  let U := fun i => pieceCost s (z i).1
  let T := fun i => totalCost s (z i).1 (H i)
  let x := fun i => load (z i)
  have b : Budget T := fun i =>
    (enough (fun i => (z i).1) i).trans (floor ..)
  have a := Fixed.var (F:=F) (X:=Grove.Loaded F)
  have q : Fixed F (fun _ : Grove.Loaded F => blank F) := by unfold blank; circuit
  have c : ∀ i j, j < n i → 1 ≤ U i j :=
    fun _ _ _ => (le_add_of_nonneg_left (by positivity)).trans (piece_min ..)
  refine Paid.amortized (n:=n) (s:=h) (U:=U) b c 1
    (fun i => by rw [Nat.cast_one,one_mul]; exact total (g i) hs.le) (a.snd.snd.fst.paid x b)
    (q.empty.paid x b) ?_
  let y := fun j : Tick n => ((x j.1,j.2.val),h j.1 j.2.val)
  have l : Budget (fun j : Tick n => U j.1 j.2.val) := fun j => c _ _ j.2.isLt
  have u := Paid.input (F:=F) (a:=y) (T:=fun j => U j.1 j.2.val)
  have v := u.fst.seq (paid_piece P hs (fun j : Tick n => z j.1)
    (fun j => j.2.val) (fun j => j.2.isLt))
  have k := Fixed.var (F:=F) (X:=((Grove.Loaded F × ℕ) × Mem (Entry F)) × Entry F)
  exact (u.pair v).thenFixed
    (k.fst.snd.put (k.fst.fst.fst.snd.snd.snd.get k.fst.fst.snd) k.snd) l



end NR15.Root.Mid.Dense
