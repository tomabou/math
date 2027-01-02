import NR53.Front
import NR53.AllPasses

/-! One issued direction costs linear time in the inspected prefix.
All three tables of witnesses are built by scans. -/
set_option autoImplicit false
namespace NR53.Front
section
variable {F X : Type} [Field F] [DecidableEq F]
  {z : X → Job F} {b : X → Info} {j : X → ℕ}

theorem exists_cost (a : Fixed F z) (d : Fixed F b) :
    Fixed F (fun k => existsHit (z k) (b k)) :=
  (d.fst.lt (size_cost a)).both (collides_cost a d.fst)

theorem choose_cost (a : Fixed F z) (d : Fixed F b) :
    Fixed F (fun k => choose (z k) (b k)) :=
  (exists_cost a d).branch (.by_test
    ((old_cost a d.fst).fst.snd.fst.lt (old_cost a a.snd.snd).fst.snd.fst)
    d.fst a.snd.snd) a.snd.snd

theorem member_cost (a : Fixed F z) (d : Fixed F b) (h : Fixed F j) :
    Fixed F (fun k => member (z k) (b k) (j k)) := by
  have q := (old_cost a h).fst.fst
  exact (exists_cost a d).both ((q.eq (old_cost a a.snd.snd).fst.fst).either
    ((d.snd.fst.get q).eq (.num 0)).neg)

theorem recolor_cost (a : Fixed F z) (d : Fixed F b) (h : Fixed F j) :
    Fixed F (fun k => recolor (z k) (b k) (j k)) := by
  have c := old_cost a (choose_cost a d)
  have u := (member_cost a d h).branch
    ((c.fst.fst.pair (c.fst.snd.fst.pair (.bit true))).pair c.snd) (old_cost a h)
  exact light_cost a.fst.fst d.snd.snd a.snd.fst (origin_cost a) (a.fst.fst.snd.fst.get h) u

variable {I : Type*} {T : I → ℝ}

theorem info_cost (z : I → Job F) (m : Budget T) (l : ∀ i, (size (z i) : ℝ) ≤ T i) :
    Paid F z (fun i => info (z i)) T := by
  have a := Fixed.var (F := F) (X := Job F × ℕ)
  have g := collides_cost a.fst a.snd
  have w := (Fixed.int 0).minus (old_cost a.fst a.snd).fst.snd.fst.asInt
  have h := size_cost (Fixed.var (F := F) (X := Job F))
  exact (h.argmax g w z m l).pair ((h.bucket (old_cost a.fst a.snd).fst.fst g z m l).pair
    (h.bucket (a.fst.fst.fst.snd.fst.get a.snd) (signal_cost a.fst a.snd).isZero.neg z m l))

theorem pointers_cost (w : I → Job F × Info) (m : Budget T)
    (l : ∀ i, (size (w i).1 : ℝ) ≤ T i) :
    Paid F w (fun i => pointers (w i).1 (w i).2) T := by
  have a := Fixed.var (F := F) (X := Job F × Info)
  have v := Fixed.var (F := F) (X := (Job F × Info) × ℕ)
  have e := (member_cost v.fst.fst v.fst.snd v.snd).branch
    (v.fst.fst.snd.snd.inc (.num 1)) (v.fst.fst.fst.snd.snd.fst.get v.snd)
  have r := (size_cost a.fst).paint a.fst.fst.snd.snd.fst e w m l
  have h := Fixed.var (F := F) (X := (Job F × Info) × Mem ℕ)
  have t := h.fst.fst
  have d := h.fst.snd
  have y := t.fst.snd.snd.fst
  have b := (exists_cost t d).branch
    (y.put (t.fst.fst.snd.fst.get t.snd.snd) (d.fst.inc (.num 1))) y
  exact (Paid.input.pair r).thenFixed
    (.by_test (t.snd.snd.lt t.fst.fst.fst.snd) h.snd b) m

theorem write_cost (z : I → Job F) (m : Budget T) (l : ∀ i, (size (z i) : ℝ) ≤ T i) :
    Paid F z (fun i => write (z i) (info (z i))) T := by
  apply (Paid.input.pair (info_cost z m l)).seq
  have a := Fixed.var (F := F) (X := Job F × Info)
  have v := Fixed.var (F := F) (X := (Job F × Info) × ℕ)
  exact ((book_cost a.fst).paid _ m).pair ((pointers_cost _ m l).pair
    ((size_cost a.fst).paint a.fst.fst.snd.snd.snd (recolor_cost v.fst.fst v.fst.snd v.snd)
      _ m l))

theorem visit_cost (z : I → Job F) (m : Budget T)
    (l : ∀ i, eligible (z i).1.1 (z i).1.2 (point (z i)) → (size (z i) : ℝ) ≤ T i) :
    Paid F z (fun i => visit (z i)) T := by
  have a := Fixed.var (F := F) (X := Job F)
  refine Paid.choose (b := fun i => write (z i) (info (z i))) (d := fun i => (z i).1.2)
    m ((eligible_cost a.fst.fst a.fst.snd a.snd.snd).paid z m) ?_ ?_
  · exact write_cost _ (fun i => m i.val) (fun i => l i.val i.property)
  · exact a.fst.snd.paid _ (fun i => m i.val)

end

/-! Each occupied slot remains occupied. It is therefore sufficient
to charge the inspected prefix once per index, even though the guard
is executed on every pass. -/
section
open Finset
variable {F : Type} [Field F] [DecidableEq F]

def remaining (x : Data F) (a : Desk F) :=
  ∑ i ∈ range x.1.1, if (a.1 i).1 then 0 else width x i

def work (z : Job F) :=
  1 + if eligible z.1.1 z.1.2 (point z) then size z else 0

def reserve (x : Data F) (i : ℕ) :=
  count x - i + remaining x (course x i)

omit [Field F] [DecidableEq F] in
theorem rem_le (x : Data F) (a : Desk F) :
    remaining x a ≤ 2*x.1.1*x.1.2 := by
  let m := x.1.2
  let n := x.1.1
  calc
    _ ≤ ∑ i ∈ range n, ((if i < m then n else 0) + m) := by
      apply sum_le_sum
      intro i _
      unfold width
      dsimp [m,n]
      split_ifs <;> omega
    _ = ((range n).filter (fun i => i < m)).card*n+n*m := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul]
    _ ≤ m*n+n*m := by
      have p : (range n).filter (fun i => i < m) ⊆ range m :=
        fun _ u => mem_range.mpr (mem_filter.mp u).2
      have q := card_le_card p
      rw [card_range] at q
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ q) _
    _ = _ := by unfold m n; ring

theorem take (z : Job F) (i : point z < z.1.1.1.1)
    (e : eligible z.1.1 z.1.2 (point z)) :
    remaining z.1.1 z.1.2 = size z + remaining z.1.1 (write z (info z)) := by
  have p : (z.1.2.1 (point z)).1 = false := by
    have a := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp e).1
    simpa using a.1
  unfold remaining
  have v := mem_range.mpr i
  rw [← add_sum_erase _ _ v,← add_sum_erase (range _) (fun j =>
    if ((write z (info z)).1 j).1 then 0 else width z.1.1 j) v]
  have d : (write z (info z)).1 (point z) = (true,
      (lookup z.1.1 z.1.2 (point z)).1.1,
      read z.1.1 (lookup z.1.1 z.1.2 (point z)) (point z) /
        read z.1.1 (lookup z.1.1 z.1.2 (point z)) (lookup z.1.1 z.1.2 (point z)).1.1) :=
    store_same ..
  rw [p,d]
  simp only [Bool.false_eq_true,ite_false,ite_true,zero_add]
  apply congrArg (width z.1.1 (point z) + ·)
  apply sum_congr rfl
  intro j h
  rw [show (write z (info z)).1 j = z.1.2.1 j from
    store_other _ _ (mem_erase.mp h).1]

theorem charge (x : Data F) (i : ℕ) (h : i < count x) :
    work (jobs x i (course x i)) + reserve x (i+1) = reserve x i := by
  have n : 0 < x.1.1 := by
    by_contra! d
    simp [count,Nat.eq_zero_of_le_zero d] at h
  let z := jobs x i (course x i)
  have u : point z < x.1.1 := Nat.mod_lt _ n
  have m : course x (i+1) = visit z := rfl
  change work z + _ = _
  rw [reserve,reserve,m,visit,work]
  by_cases e : eligible z.1.1 z.1.2 (point z)
  · rw [ite_eq_left e,ite_eq_left e]
    have v : remaining x (course x i) = size z + remaining x (write z (info z)) := take z u e
    omega
  · rw [ite_eq_right e,ite_eq_right e]
    change 1+0+(count x-(i+1)+remaining x (course x i)) = _
    omega

theorem reserve_le (x : Data F) : reserve x 0 ≤ 8*((x.1.1+1)*(x.1.2+1)) := by
  rw [reserve,Nat.sub_zero]
  apply le_trans (Nat.add_le_add_left (rem_le x (course x 0)) _)
  rw [count]; nlinarith

end

/-! Uniform end-to-end cost of the static scan. No dimension or
iteration-dependent term can be hidden in the constant. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {u : X → ℕ} {T : I → ℝ}

theorem zero_cost (a : Fixed F u) :
    Fixed F (fun i => zeroCard (F := F) (u i)) :=
  (a.pair ((Fixed.num 0).pair (.bit false))).pair
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))

theorem setup_cost (x : I → Data F) (m : Budget T)
    (n : ∀ i, ((x i).1.1 : ℝ) ≤ T i) (r : ∀ i, ((x i).1.2 : ℝ) ≤ T i) :
    Paid F x (fun i => setup (x i)) T := by
  have d := Fixed.var (F := F) (X := Data F)
  have a := Fixed.var (F := F) (X := Data F × ℕ)
  have k := a.fst.snd.fst.get a.snd
  have h := d.fst.fst.bucket k (a.fst.snd.snd.snd.get a.snd).isZero.neg x m n
  have l := d.fst.snd.bucket k (.bit true) x m r
  have v := Fixed.var (F := F) (X := (Data F × Mem ℕ) × ℕ)
  have j := v.fst.fst.snd.fst.get v.snd
  have t := light_cost v.fst.fst v.fst.snd (.num 1)
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0))) j (zero_cost j)
  refine Paid.pair ?_ (l.pair ?_)
  · exact ((Fixed.bit false).pair ((Fixed.num 0).pair (.lit 0))).empty.paid x m
  · apply (Paid.input.pair h).seq
    exact Fixed.left.fst.fst.payTab (zero_cost (.num 0)) t _ m n

theorem scan_paid (x : I → Data F) (m : Budget T)
    (bound : ∀ i, ((x i).1.1+1:ℝ)*((x i).1.2+1:ℝ) ≤ T i) :
    Paid F x (fun i => scanAll (x i)) T := by
  let j := fun i n => jobs (x i) n (course (x i) n)
  let U := fun i n => (work (j i n) : ℝ)
  have a := Fixed.var (F := F) (X := Data F)
  have cnt := (((Fixed.num 3).times a.fst.snd).inc (.num 1)).times
    (a.fst.fst.inc a.fst.fst)
  have n (i) : ((x i).1.1 : ℝ) ≤ T i := by nlinarith [bound i]
  have r (i) : ((x i).1.2 : ℝ) ≤ T i := by nlinarith [bound i]
  apply Paid.credit (s := fun i => course (x i)) (n := fun i => count (x i)) (U := U)
    m _ (fun i k => (reserve (x i) k : ℝ)) 8 _ _ _ (cnt.paid x m) (setup_cost x m n r)
  · have b := Fixed.var (F := F) (X := (Data F × ℕ) × Desk F)
    have e := (b.fst.fst.pair b.snd).pair
      (((Fixed.num 2).inc b.fst.snd).pair (b.fst.snd.rem b.fst.fst.fst.fst))
    have w (z : Job F) : 1 ≤ (work z : ℝ) := by
      exact_mod_cast Nat.le_add_right 1 _
    apply (e.paid _ (fun _ => w _)).seq
    refine visit_cost _ (fun _ => w _) ?_
    intro y h
    change (size (j y.1 y.2.val) : ℝ) ≤ (work (j y.1 y.2.val) : ℝ)
    change eligible (j y.1 y.2.val).1.1 (j y.1 y.2.val).1.2 (point (j y.1 y.2.val)) = true at h
    exact Nat.cast_le.mpr (by rw [work,ite_eq_left h]; exact Nat.le_add_left ..)
  · intro i k _
    unfold U work
    exact_mod_cast Nat.le_add_right 1 _
  · intro i
    calc
      _ ≤ 8 * (((x i).1.1+1:ℝ)*((x i).1.2+1:ℝ)) := by exact_mod_cast reserve_le (x i)
      _ ≤ _ := by push_cast; gcongr; exact bound i
  · intros; positivity
  · intro i k h
    exact (show U i k + (reserve (x i) (k+1) : ℝ) = (reserve (x i) k : ℝ) by
      unfold U j; exact_mod_cast charge (x i) k h).le

end

/-! Interpretation of the scan arrays. The only matrix assumption
relates individual input entries to the underlying alternating form.
A pointer targets a row, or the part is a single column-only part. -/
section
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n} {t : ℕ}

section

def small (n m : ℕ) := univ.filter (fun i : Fin n => i.val < m)

@[simp] theorem small_mem {m : ℕ} : i ∈ small n m ↔ i.val < m := by simp [small]

structure InputOK (R : Hubs D H) (x : Data F) : Prop where
  length : x.1.1 = n
  bound : x.1.2 ≤ n
  hub : ∀ i : Fin n, x.2.1 i.val = (R.hub (R.ofAxis i)).val
  mat : ∀ i j : Fin n, edge x i.val j.val = D.B i j
  input : ∀ i : Fin n, x.2.2.2 i.val = D.c i
  color : Graded D.B (side (small n x.1.2)) Bool.not
  mono : ∃ q, MonoRow (side (small n x.1.2)) q D.c

structure Stored (b : Book F) (L : Posted F (Fin n)) : Prop where
  flag : ∀ i : Fin n, (b i.val).1 = true ↔ L.used i
  matchV : ∀ i : Fin n, L.used i → ∃ j : Fin n, (b i.val).2.1 = j.val ∧
    L.v i = axis F i - (b i.val).2.2 • axis F j

structure Matches (x : Data F) (c : Card F) (w : Cell F (Fin n)) : Prop where
  pin : c.1.1 = w.pin.val
  time : c.1.2.1 = w.time
  wide : c.1.2.2 = true ↔ w.wide
  line : ∀ i : Fin n, read x c i.val = w.entry i

def LocalOnly (R : Hubs D H) (x : Data F) (M : Table F H (Fin n)) (h : H) :=
  (∀ l, M l = M h → l = h) ∧ (∀ i : Fin n, R.ofAxis i = h → ¬ i.val < x.1.2)

def Routes (R : Hubs D H) (x : Data F) (a : Desk F) (M : Table F H (Fin n)) (h : H) :=
  (a.2.1 (R.hub h).val = 0 ∧ LocalOnly R x M h ∧
    Matches x (a.2.2 (R.hub h).val) (M h)) ∨
  ∃ j : Fin n, j.val < x.1.2 ∧ a.2.1 (R.hub h).val = j.val+1 ∧ M (R.ofAxis j) = M h

structure Presents (R : Hubs D H) (x : Data F) (a : Desk F) (s : State F H (Fin n)) :
    Prop where
  dir : Stored a.1 s.list
  rows : ∀ i : Fin n, i.val < x.1.2 → Matches x (a.2.2 i.val) (s.rooms (R.ofAxis i))
  links : ∀ h, Routes R x a s.rooms h

omit [DecidableEq F] [Fintype U] in
theorem Presents.get (d : InputOK R x) (u : Presents R x a s) (i : Fin n) :
    Matches x (lookup x a i.val) (s.rooms (R.ofAxis i)) := by
  rw [lookup,d.hub,slot]
  rcases u.links (R.ofAxis i) with ⟨z,_,m⟩|⟨j,m,z,e⟩
  · rw [z,ite_eq_left rfl]; exact m
  · rw [z,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,← e]
    exact u.rows j m

omit [DecidableEq F] [Fintype U] in
theorem permitted (d : InputOK R x) (u : Presents R x a s) (i : Fin n) :
    eligible x a i = true ↔ R.pending s i := by
  have m := u.get d i
  by_cases v : (s.rooms (R.ofAxis i)).wide
  · simp [eligible,(m.wide.mpr v),m.time,m.pin,← Bool.not_eq_true,u.dir.flag,
      pending,Hubs.permits,Cell.live,v,Nat.pos_iff_ne_zero,Fin.val_inj,and_comm,and_assoc,and_left_comm]
  · have y : (lookup x a i).1.2.2 = false := by simpa using mt m.wide.mp v
    simp [eligible,y,m.time,d.hub,← Bool.not_eq_true,u.dir.flag,
      pending,Hubs.permits,Cell.live,v,Nat.pos_iff_ne_zero,Fin.val_inj,and_comm,and_assoc,and_left_comm]

omit [DecidableEq F] [Fintype U] in
theorem posting (d : InputOK R x) (u : Presents R x a s) (p : R.pending s i) :
    Stored (post x a i) (R.inserted s i) := by
  have e := u.get d i
  constructor
  · intro j
    by_cases q : j = i
    · subst j; exact iff_of_true (by simp [post]) (Or.inl rfl)
    · rw [post,store_other _ _ (Fin.val_ne_of_ne q),u.dir.flag]
      exact (or_iff_right q).symm
  · intro j h
    by_cases q : j = i
    · subst j
      refine ⟨(s.rooms (R.ofAxis i)).pin,?_,?_⟩
      · simp [post,e.pin]
      · simp only [inserted,Posted.fresh,ray,Cell.fix,post,store_same,e.pin,e.line]
    · have v : s.list.used j := Or.resolve_left h q
      rw [post,store_other _ _ (Fin.val_ne_of_ne q),inserted,Posted.same _ p.2 v]
      exact u.dir.matchV j v

end

/-! Interpret contacts of an issued direction without ever building
its full coordinate vector. -/
section

abbrev task (x : Data F) (a : Desk F) (t : ℕ) (i : Fin n) : Job F := ((x,a),t,i.val)

structure Inspect (E : R.Resolution) (x : Data F) (a : Desk F)
    (t : ℕ) (s : State F H (Fin n)) (i : Fin n) : Prop where
  data : InputOK R x
  present : Presents R x a s
  state : Stable E (small n x.1.2) s t
  next : R.pending s i
  time : 2 ≤ t

namespace Inspect
variable (b : Inspect E x a t s i)
include b

omit [DecidableEq F] in
theorem stored : Stored (book (task x a t i)) (R.inserted s i) :=
  posting b.data b.present b.next

omit [DecidableEq F] in
theorem key_eq (j : Fin n) :
    key (task x a t i) j.val = (R.label s.rooms j).val := (b.present.get b.data j).pin

omit [DecidableEq F] in
theorem time_eq (j : Fin n) :
    (atOld (task x a t i) j.val).1.2.1 = (s.rooms (R.ofAxis j)).time :=
  (b.present.get b.data j).time

omit [DecidableEq F] in
theorem signal_eq (j : Fin n) :
    signal (task x a t i) j = contact D (R.inserted s i) i j := by
  obtain ⟨y,v,h⟩ := b.stored.matchV i (Or.inl rfl)
  change edge x j.val i.val - (book (task x a t i) i.val).2.2 *
    edge x j.val (book (task x a t i) i.val).2.1 = _
  rw [v,b.data.mat,b.data.mat,contact,h,mulVec_sub,mulVec_smul]
  change _ = D.B j ⬝ᵥ axis F i - _ * (D.B j ⬝ᵥ axis F y)
  rw [dot_axis,dot_axis]

theorem collide_iff (j : Fin n) : collides (task x a t i) j.val = true ↔
    (R.inserted s i).sees D i j ∧ R.label s.rooms j ≠ R.label s.rooms i := by
  let z := task x a t i
  have e : point z = i.val := rfl
  change collides z j.val = true ↔ _
  unfold collides
  dsimp only
  rw [e,Bool.and_eq_true,Bool.and_eq_true,b.key_eq,b.key_eq,b.stored.flag,
    Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_false_iff_not]
  by_cases u : (R.inserted s i).used j
  · obtain ⟨y,w,h⟩ := b.stored.matchV j u
    rw [w,b.signal_eq,b.signal_eq,Posted.sees,h,sub_dotProduct,smul_dotProduct,
        axis_dot,axis_dot,smul_eq_mul]
    simp [u,contact,Fin.val_inj,and_comm,z]
  · simp [Posted.sees,u]

omit [DecidableEq F] in
theorem size_le : size (task x a t i) ≤ n := by
  change (if i.val < x.1.2 then x.1.1 else x.1.2) ≤ n
  split
  · exact b.data.length.le
  · exact b.data.bound

omit [DecidableEq F] in
theorem reaches (e : contact D (R.inserted s i) i j ≠ 0) :
    j.val < size (task x a t i) := by
  change j.val < if i.val < x.1.2 then x.1.1 else x.1.2
  split
  · rw [b.data.length]; exact j.isLt
  next v => exact small_mem.mp (b.state.first_small (mt small_mem.mp v) e)

omit [DecidableEq F] in
theorem within (e : (R.inserted s i).sees D i j) :
    j.val < size (task x a t i) := by
  change j.val < if i.val < x.1.2 then x.1.1 else x.1.2
  split
  · rw [b.data.length]; exact j.isLt
  next v => exact small_mem.mp (b.state.sees_small (mt small_mem.mp v) e)

end Inspect

end

/-! The first nonzero contact of a part is encoded separately from
its preferred hub. The array may omit a suffix known to be zero. -/
section

structure Caught (R : Hubs D H) (r : Fin n → F) (hits : Mem ℕ)
    (p : H → Fin n) : Prop extends R.Picks r p where
  found : ∀ h, hits (R.hub h).val ≠ 0 ↔ R.Hits r h
  other : ∀ h, R.Hits r h → r (R.hub h) = 0 → hits (R.hub h).val = (p h).val+1

omit [Fintype U] in
theorem catch_hits (d : InputOK R x) (r : Fin n → F) (f : ℕ → F) (m : ℕ)
    (u : m ≤ n) (e : ∀ i : Fin n, f i = r i) (b : ∀ i : Fin n, r i ≠ 0 → i.val < m) :
    ∃ p, Caught R r (bucket x.2.1 (fun i => !(decide (f i = 0))) m) p := by
  let take := fun i => !(decide (f i = 0))
  let w := bucket x.2.1 take m
  have q (i : Fin n) : take i.val = true ↔ r i ≠ 0 := by
    dsimp only [take]
    rw [Bool.not_eq_true',decide_eq_false_iff_not,e]
  have y (i : Fin n) (h : H) : x.2.1 i.val = (R.hub h).val ↔ R.ofAxis i = h := by
    rw [d.hub,Fin.val_inj]
    exact (Function.LeftInverse.injective R.own).eq_iff
  have g (h : H) : w (R.hub h).val ≠ 0 ↔ R.Hits r h := by
    rw [show w = bucket x.2.1 take m from rfl,bucket_iff]
    constructor
    · rintro ⟨l,h₁,h₂,h₃⟩
      let i : Fin n := ⟨l,h₁.trans_le u⟩
      exact ⟨i,(y i h).mp h₃,(q i).mp h₂⟩
    · rintro ⟨i,a,v⟩
      exact ⟨_,b i v,(q i).mpr v,(y i h).mpr a⟩
  have z (h : H) : ∃ i : Fin n, (R.Hits r h → R.ofAxis i = h ∧ r i ≠ 0) ∧
      (r (R.hub h) ≠ 0 → i = R.hub h) ∧
      (R.Hits r h → r (R.hub h) = 0 → w (R.hub h).val = i.val+1) := by
    by_cases a : r (R.hub h) = 0
    · rcases bucket_good x.2.1 take m (R.hub h).val with ⟨l,_⟩|⟨j,k,o,l,t⟩
      · exact ⟨R.hub h,fun v => ((g h).mpr v l).elim,fun _ => rfl,
          fun v => ((g h).mpr v l).elim⟩
      · let i : Fin n := ⟨j,k.trans_le u⟩
        exact ⟨i,fun _ => ⟨(y i h).mp l,(q i).mp o⟩,fun v => (v a).elim,fun _ _ => t⟩
    · exact ⟨_,fun _ => ⟨R.own _,a⟩,fun _ => rfl,fun _ v => (a v).elim⟩
  choose p l o k using z
  exact ⟨p,⟨fun h j => (l h j).1,fun h j => (l h j).2,o⟩,g,k⟩

end

end

end NR53.Front
