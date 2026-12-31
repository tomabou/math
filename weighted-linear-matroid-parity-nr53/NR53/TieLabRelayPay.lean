import NR53.TieLabRelayRoom

/-! A coefficient is the translated unit pivot vector plus the single displacement on this axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Relay
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ} {u : Postorder.Split.Table}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
open Wedge.Spin.Crop
variable {z : Image F} {src dst : Mem ℕ}
variable {r : Request F}

namespace Valid
variable (v : Valid r) (b₀ : k < r.1.2.2)
  (lo : cut (cuts r) k ≤ o) (hi : o < cut (cuts r) (k+1)) (i₀ : i < r.2.1)

include v b₀ lo hi i₀

theorem active :
    ((packet r).2.1.2 o).2.2.2.2 i = true ↔ (track r k i).1 ≤ o := by
  change mask (locked (translate r)) o i = true ↔ _
  have q := hi.trans_le (v.blocks.upper b₀)
  rw [mask,first,get_entry q,v.at_block b₀ lo hi,get_signal b₀ i₀]
  simp

theorem value :
    (packet r).2.2 o i =
      (if decide (i = ((packet r).2.1.2 o).1) then 1 else 0) +
      (if decide (o = (track r k i).2.1) then (track r k i).2.2 else 0) := by
  change coeff (locked (translate r)) o i =
    (if decide (i = ((locked (translate r)).2.1 o).1) then 1 else 0) + _
  have q := hi.trans_le (v.blocks.upper b₀)
  simp only [coeff,get_entry q,v.at_block b₀ lo hi,get_signal b₀ i₀]

end Valid

/-! The translated archive is immediately usable for the fast refill algorithm. -/
theorem Valid.indexed (v : Valid r) :
    Fast.Good (report r a labels fees) (ranges r) := by
  refine ⟨v.blocks,?_,?_,?_⟩
  · intro k b i e
    change k < r.1.2.2 at b
    change i < r.2.1 at e
    change cut (cuts r) k ≤ first (locked (translate r)) k i ∧
      first (locked (translate r)) k i ≤ cut (cuts r) (k+1)
    rw [first,get_signal b e]
    exact v.height b i
  · intro k b o l t i e
    change k < r.1.2.2 at b
    change i < r.2.1 at e
    change ((packet r).2.1.2 o).2.2.2.2 i = true ↔ first (locked (translate r)) k i ≤ o
    rw [v.active b l t e,first,get_signal b e]
  intro k b o l t i e f
  change k < r.1.2.2 at b
  change i < r.2.1 at e
  change whereAt (locked (translate r)) k i = o
  rw [whereAt,get_signal b e]
  by_contra d
  change (packet r).2.2 o i -
    (if decide (i = ((packet r).2.1.2 o).1) then 1 else 0) ≠ 0 at f
  rw [v.value b l t e,ite_eq_right (show decide (o = (track r k i).2.1) ≠ true from
    fun p => d (of_decide_eq_true p).symm),add_zero,sub_self] at f
  exact f rfl

/-! Translation of a marked coefficient is exact even when a directory has an arbitrary unused entry. -/
theorem retrieve {f : ℕ → F} (h : f (c+o) ≠ 0 → b = c+o) :
    (if decide (o = b-c) then (if b < c then 0 else f b) else 0) = f (c+o) := by
  by_cases z : b = c+o
  · simp [z]
  have q : f (c+o) = 0 := of_not_not (fun t => z (h t))
  rw [q]
  split
  next t =>
    have e := of_decide_eq_true t
    rw [ite_eq_left (by omega : b < c)]
  rfl

theorem Valid.original (v : Valid r) (w : o < count r) (f : i < r.2.1)
    (t : r.2.2.1 i < r.1.1.1.width)
    (p : i = r.2.2.2 (Fast.peak r.1.1.1 (base r+o)) ↔
      r.2.2.1 i = Fast.peak r.1.1.1 (base r+o)) :
    (((packet r).2.1.2 o).2.2.2.2 i = true ↔
      (r.1.1.1.flags (base r+o)).2.2.2.2 (r.2.2.1 i) = true) ∧
    (packet r).2.2 o i = r.1.1.1.vectors (base r+o) (r.2.2.1 i) := by
  obtain ⟨k,b,l,h⟩ := v.blocks.inside w
  change k < r.1.2.2 at b
  have g := v.bounds b l h
  have a := v.source b
  refine ⟨?_,?_⟩
  · rw [v.active b l h f,v.good.live _ a _ g.1 g.2 _ t]
    simp only [track,ite_eq_left t]
    omega
  rw [v.value b l h f,get_peak w]
  simp only [track,ite_eq_left t]
  rw [retrieve (f:=fun j => Fast.delta r.1.1.1 j (r.2.2.1 i))
    (v.good.hit _ a _ g.1 g.2 _ t)]
  unfold Fast.delta
  simp only [decide_eq_true_eq,p]
  abel

/-! An unsupported ambient coordinate is absent and its coefficient vanishes. -/
theorem Valid.zero (v : Valid r) (w : o < count r) (f : i < r.2.1)
    (t : r.1.1.1.width ≤ r.2.2.1 i)
    (p : i ≠ r.2.2.2 (Fast.peak r.1.1.1 (base r+o))) :
    ((packet r).2.1.2 o).2.2.2.2 i ≠ true ∧ (packet r).2.2 o i = 0 := by
  obtain ⟨k,b,l,h⟩ := v.blocks.inside w
  change k < r.1.2.2 at b
  constructor
  · intro q
    have u := (v.active b l h f).mp q
    simp only [track,ite_eq_right (not_lt.mpr t)] at u
    rw [cut_get b] at h
    exact h.not_ge u
  rw [v.value b l h f,get_peak w]
  simp [track,not_lt.mpr t,p]

theorem col_at {y : Refill.File F} (w : o < y.count) (i : Fin n) :
    (orderTag n y.tape).col o i = y.vectors o i.val :=
  rectangle_in _ w i.isLt

theorem packet_col (w : o < count r) (i : Fin m) :
    (orderTag m (packet r)).col o i = (packet r).2.2 o i.val :=
  rectangle_in _ w i.isLt

/-! Computing a local environment by restriction of the original tape. -/
structure Index (e : Fin m ↪ Fin n) (go back : Mem ℕ) : Prop where
  forward : ∀ j, go j.val = (e j).val
  reverse : ∀ j, back (e j).val = j.val
  absent : ∀ i : Fin n, i ∉ Set.range e → m ≤ back i.val

theorem Valid.clip (v : Valid r)
    (width : r.1.1.1.width = n) (localWidth : r.2.1 = m)
    (g : Index e r.2.2.1 r.2.2.2)
    (pivot : ∀ o < count r, ∃ j, Fast.peak r.1.1.1 (base r + o) = (e j).val) :
    Back.Clip e (orderTag n r.1.1.1.tape) (orderTag m (packet r)) (base r) := by
  have read (o) (t : o < count r) (i : Fin m) :
      (((packet r).2.1.2 o).2.2.2.2 i.val = true ↔
        (r.1.1.1.flags (base r+o)).2.2.2.2 (e i).val = true) ∧
      (packet r).2.2 o i.val = r.1.1.1.vectors (base r+o) (e i).val := by
    have d : i.val < r.2.1 := i.isLt.trans_eq localWidth.symm
    rw [← g.forward i]
    refine v.original t d ?_ ?_
    · rw [width,g.forward]
      exact (e i).isLt
    obtain ⟨j,z⟩ := pivot _ t
    rw [z,g.reverse,g.forward]
    exact ⟨fun f => congrArg Fin.val (congrArg e (Fin.ext f)),
      fun f => congrArg Fin.val (e.injective (Fin.ext f))⟩
  refine ⟨fun _ h i => (read _ h i).1,fun _ h => get_len h,fun _ h => get_base h,?_,?_⟩
  · intro o h j t
    change ((packet r).2.1.2 o).1 = j.val
    change Fast.peak r.1.1.1 (base r+o) = (e j).val at t
    rw [get_peak h,t,g.reverse]
  intro o h i
  rw [packet_col h,col_at (v.room_at h)]
  exact (read _ h i).2

/-! Read preservation and support when a local tape is expanded to its full ambient width. -/
namespace Valid
variable (v : Valid r) (width : r.1.1.1.width = m) (ambient : r.2.1 = n)
  (g : Index e r.2.2.2 r.2.2.1)
  (pivot : ∀ o < count r, Fast.peak r.1.1.1 (base r + o) < m)

include v width ambient g pivot

theorem on_image (t : o < count r) (i : Fin m) :
    (((packet r).2.1.2 o).2.2.2.2 (e i).val = true ↔
      (r.1.1.1.flags (base r+o)).2.2.2.2 i.val = true) ∧
    (packet r).2.2 o (e i).val = r.1.1.1.vectors (base r+o) i.val := by
  have d : (e i).val < r.2.1 := (e i).isLt.trans_eq ambient.symm
  have p := pivot o t
  let j : Fin m := ⟨_,p⟩
  have y : r.2.2.2 (Fast.peak r.1.1.1 (base r+o)) = (e j).val := g.forward j
  have h := v.original t d (show _ < r.1.1.1.width from by
    rw [width,g.reverse];exact i.isLt) (by
      rw [y,g.reverse]
      exact ⟨fun f => congrArg Fin.val (e.injective (Fin.ext f)),
        fun f => congrArg Fin.val (congrArg e (show i = j from Fin.ext f))⟩)
  rwa [g.reverse] at h

theorem off_image (t : o < count r) (i : Fin n) (b : i ∉ Set.range e) :
    ((packet r).2.1.2 o).2.2.2.2 i.val ≠ true ∧ (packet r).2.2 o i.val = 0 := by
  refine v.zero t (i.isLt.trans_eq ambient.symm) (width.trans_le (g.absent _ b)) ?_
  let j : Fin m := ⟨_,pivot o t⟩
  intro f
  exact b ⟨j,Fin.ext ((g.forward j).symm.trans f.symm)⟩

end Valid

/-! Full extension of a local file has the inserted-archive certificate required by the reconstruction lemma. -/
def expand (y : Refill.File F) (vr : Fast.Ranges) (n : ℕ) (go back : Mem ℕ) :=
  request y vr 0 vr.1.1 n back go

theorem valid_expand (v : Fast.Good y vr) :
    Valid (expand y vr n src dst) :=
  ⟨v,(Nat.zero_add _).le⟩

theorem start_expand (v : Fast.Good y vr) :
    base (expand y vr n src dst) = 0 := v.partition.zero

theorem count_expand (v : Fast.Good y vr) :
    count (expand y vr n src dst) = y.count := by
  rw [count,start_expand v,Nat.sub_zero]
  change cut vr.1 (0+vr.1.1) = _
  rw [Nat.zero_add,v.partition.last]

theorem inserted (v : Fast.Good y vr) (w : y.width = m)
    (g : Index e src dst) (z : ∀ o < y.count, Fast.peak y o < m) :
    Back.Inserted e (orderTag n (packet (expand y vr n src dst))) (orderTag m y.tape) 0 := by
  let r := expand y vr n src dst
  have h : Valid r := valid_expand v
  have q : base r = 0 := start_expand v
  have l : count r = y.count := count_expand v
  have b (o) (u : o < y.count) : o < count r := u.trans_eq l.symm
  have p : ∀ o < count r, Fast.peak r.1.1.1 (base r + o) < m := by
    intro o t
    rw [q,Nat.zero_add]
    exact z _ (t.trans_eq l)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · change 0+y.count ≤ count r
    rw [Nat.zero_add,l]
  · intro o t i
    have d := (h.on_image w rfl g p (b _ t) i).1
    rw [q,Nat.zero_add] at d
    rw [Nat.zero_add]
    exact d
  · intro o t i s
    rw [Nat.zero_add] at s
    by_contra f
    exact (h.off_image w rfl g p (b _ t) i f).1 s
  · intro o t
    have u := get_len (b _ t)
    rw [q] at u
    rw [Nat.zero_add] at u ⊢
    exact u
  · intro o t
    have u := get_base (b _ t)
    rw [q] at u
    rw [Nat.zero_add] at u ⊢
    exact u
  · intro o t i s
    change Fast.peak y o = i.val at s
    change ((packet r).2.1.2 (0+o)).1 = (e i).val
    rw [Nat.zero_add,get_peak (b _ t),q,Nat.zero_add]
    change src (Fast.peak y o) = (e i).val
    rw [s,g.forward]
  intro o t
  funext i
  rw [Nat.zero_add,packet_col (b _ t)]
  by_cases a : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := a
    rw [Back.on_image,col_at (y:=y) (o:=o) t]
    have d := (h.on_image w rfl g p (b _ t) j).2
    rw [q,Nat.zero_add] at d
    exact d
  rw [Back.outside _ _ _ a]
  exact (h.off_image w rfl g p (b _ t) _ a).2

/-! Retain every scalar at a root that does not require repricing. -/
def identity (n : ℕ) := tab 0 n id
def copy (y : Refill.File F) (vr : Fast.Ranges) (j l n : ℕ) :=
  request y vr j l n (identity n) (identity n)

theorem Valid.same (v : Valid r) (n₀ : r.1.1.1.width = n) (n₁ : r.2.1 = n)
    (s : r.2.2.1 = identity n) (t : r.2.2.2 = identity n)
    (p : ∀ o < count r, Fast.peak r.1.1.1 (base r + o) < n) :
    Copies n r.1.1.1.tape (base r) (packet r) 0 (count r) := by
  intro o w
  rw [Nat.zero_add]
  have u : r.2.2.2 (Fast.peak r.1.1.1 (base r+o)) = Fast.peak r.1.1.1 (base r+o) := by
    rw [t,identity,tab_in _ _ (p _ w),id_eq]
  have read (i : Fin n) :
      (((packet r).2.1.2 o).2.2.2.2 i.val = true ↔
        (r.1.1.1.flags (base r+o)).2.2.2.2 i.val = true) ∧
      (packet r).2.2 o i.val = r.1.1.1.vectors (base r+o) i.val := by
    have d : r.2.2.1 i.val = i.val := by rw [s,identity,tab_in _ _ i.isLt,id_eq]
    have h := v.original w (i.isLt.trans_eq n₁.symm)
      (d.trans_lt (i.isLt.trans_eq n₀.symm)) (by rw [d,u])
    rwa [d] at h
  refine ⟨w,fun i => (read i).1,get_len w,get_base w,(get_peak w).trans u,?_⟩
  funext i
  rw [packet_col w,col_at (v.room_at w)]
  exact (read i).2

theorem copies (v : Fast.Good y vr) (w : y.width = n)
    (u : j+l ≤ vr.1.1) (p : ∀ o < y.count, Fast.peak y o < n) :
    Copies n y.tape (cut vr.1 j) (packet (copy y vr j l n)) 0
      (cut vr.1 (j+l)-cut vr.1 j) := by
  have h : Valid (copy y vr j l n) := ⟨v,u⟩
  exact h.same w rfl rfl rfl (fun _ t => p _ (h.room_at t))

/-! Programs for all scalar translations, including the search for the original block number. -/
section
variable {X : Type} {f : X → Request F} {t : X → ℕ}

theorem fixed_base (u : Fixed F f) : Fixed F (fun z => base (f z)) :=
  (u.fst.fst.snd.fst.snd.get u.fst.snd.fst).snd

theorem fixed_end (u : Fixed F f) (v : Fixed F t) :
    Fixed F (fun z => endAt (f z) (t z)) :=
  (u.fst.fst.snd.fst.snd.get (u.fst.snd.fst.inc v)).snd.dec (fixed_base u)

theorem fixed_count (u : Fixed F f) : Fixed F (fun z => count (f z)) :=
  fixed_end u u.fst.snd.snd

theorem fixed_info : Fixed F (fun z : (Request F × ℕ) × ℕ => info z.1.1 z.1.2 z.2) := by
  have q := Fixed.var (F:=F) (X:=(Request F × ℕ) × ℕ)
  have r := q.fst.fst
  have i := (fixed_base r).inc q.fst.snd
  have t := r.fst.fst.fst.fst.fst.snd.snd.snd.fst.snd.get i
  exact (r.snd.snd.snd.get t.fst).pair
    (t.snd.snd.fst.pair (t.snd.snd.snd.fst.pair (q.snd.dec r.fst.snd.fst)))

theorem fixed_track : Fixed F (fun z : Request F × ℕ × ℕ => track z.1 z.2.1 z.2.2) := by
  have z := Fixed.var (F:=F) (X:=Request F × ℕ × ℕ)
  have r := z.fst
  have t := r.snd.snd.fst.get z.snd.snd
  have u := fixed_base r
  have h := r.fst.snd.fst.inc z.snd.fst
  have y := r.fst.fst.fst
  have a := (r.fst.fst.snd.snd.fst.get h).get t
  have b := (r.fst.fst.snd.snd.snd.get h).get t
  exact (t.lt (Restitch.Slim.fix_size y)).by_test
    ((a.dec u).pair ((b.dec u).pair ((b.lt u).by_test (.lit 0) (Fast.fixed_delta y b t))))
    ((fixed_end r (z.snd.fst.inc (.num 1))).pair ((Fixed.num 0).pair (.lit 0)))

theorem paid_entry (a : ι → Request F × ℕ) :
    Paid F a (fun i => entry (a i).1 (a i).2)
      (fun i => (logFactor (a i).1.1.1.2.1.1:ℝ)) := by
  have y := Fixed.var (F:=F) (X:=(Request F × ℕ) × ℕ)
  have z := Fixed.var (F:=F) (X:=Request F × ℕ)
  have w := y.fst.fst.fst.fst.snd.fst
  have u := (fixed_base y.fst.fst).inc y.fst.snd
  have t := (y.snd.lt w.fst).branch (u.lt (w.snd.get (y.snd.inc (.num 1))).snd) (.bit true)
  have l := Bisect.paid (a:=a) (f:=fun i => Fast.past (a i).1.1.1.2.1
      (base (a i).1+(a i).2)) (T:=fun _ => 1) (fun _ => le_rfl) z.fst.fst.fst.snd.fst.fst
    (t.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at l
  exact (Paid.input.pair l).thenFixed fixed_info (Budget.of_nat (fun _ => logFactor_pos _))

/-! The total charge separates the number of old records from the size of the newly issued rectangular directory. -/
def price (r : Request F) : ℝ :=
  ((count r:ℝ)+1) * ((r.1.1.2.1.1:ℝ)+1) + ((r.1.2.2:ℝ)+1) * ((r.2.1:ℝ)+1)

theorem size_le (r : Request F) : (size (translate r):ℝ)+1 ≤ price r := by
  change ((count r+r.2.1*r.1.2.2:ℕ):ℝ)+1 ≤ _
  unfold price
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) (count r),Nat.cast_nonneg (α:=ℝ) r.2.1,
    Nat.cast_nonneg (α:=ℝ) r.1.2.2,Nat.cast_nonneg (α:=ℝ) r.1.1.2.1.1]

theorem price_pos (r : Request F) : 1 ≤ price r :=
  (le_add_of_nonneg_left (by positivity)).trans (size_le r)

theorem entries_le (r : Request F) :
    (count r:ℝ) * logFactor r.1.1.2.1.1 ≤ price r := by
  have h : logFactor r.1.1.2.1.1 < r.1.1.2.1.1 + 2 := Nat.log_lt_self _ (by omega)
  have t : (logFactor r.1.1.2.1.1:ℝ) ≤ (r.1.1.2.1.1:ℝ)+1 :=
    by exact_mod_cast Nat.le_of_lt_succ h
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) t (by positivity) (by positivity)

theorem cells_le (r : Request F) :
    ((r.1.2.2:ℝ)+1) * ((r.2.1:ℝ)+1) ≤ price r := le_add_of_nonneg_left (by positivity)

/-! Issuing a tape, two live directories and their executable readers from the remapping arrays. -/
theorem paid_translate (a : ι → Request F) :
    Paid F a (fun i => translate (a i)) (fun i => price (a i)) := by
  have h : Budget (fun i => price (a i)) := fun _ => price_pos _
  have z := Fixed.var (F:=F) (X:=Request F)
  have q := Fixed.var (F:=F) (X:=Request F × ℕ)
  have b := z.fst.snd.snd
  have n := fixed_count z
  have r := (b.inc (.num 1)).payTab ((Fixed.num 0).pair (.num 0))
    ((Fixed.num 0).pair (fixed_end q.fst q.snd)) a h (fun i => by
      push_cast
      exact (le_mul_of_one_le_right (by positivity) (by simp)).trans (cells_le _))
  have t : Paid F a (fun i => tab (0,0,0,0) (count (a i)) (entry (a i)))
      (fun i => price (a i)) := by
    have u : Budget (fun i => (logFactor (a i).1.1.2.1.1:ℝ)) :=
      Budget.of_nat fun _ => logFactor_pos _
    refine Paid.tabulate h u 1 (fun i => by rw [Nat.cast_one,one_mul];exact entries_le _)
      (n.paid a h) ?_ (paid_entry _)
    exact ((Fixed.num 0).pair ((Fixed.int 0).pair ((Fixed.int 0).pair (.num 0)))).paid a h
  have g := Flat.copy (f:=track) a ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))
    b z.snd.fst fixed_track h (fun i => by
      apply le_trans _ (cells_le _)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  exact ((n.paid a h).pair ((b.paid a h).pair r)).pair ((z.snd.fst.paid a h).pair (t.pair g))

theorem paced (a : ι → Request F) (q : ∀ i, 1 ≤ Q i) :
    Paced F a (fun i => run (a i)) (fun i => price (a i)) Q :=
  ((paid_translate a).paced _).seq (issue _ (fun _ => size_le _) q)

end

end NR53.Repair.Actual.Forest.Relay
