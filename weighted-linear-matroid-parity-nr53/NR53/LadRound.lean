import NR53.LadTower
import NR53.LadPass

/-! One upward step refreshes every active flag of the new upper
layer. Earlier layers retain all their mask and cursor invariants. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack

section
variable {F V : Type} [Field F] [DecidableEq F]
namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

section
variable {q : Job F} {x : (D.stack F k).M} {A : D.R (k+1) → D.R k → F}

def Updated (D : Scheme V) (t k : ℕ) (q : Job F) (x : (D.stack F k).M) :=
  Valid q k ∧ D.Shown t (pass q k) k x

theorem same (q : Job F) (k : ℕ) : Same k (pass q k) (pass q (k+1)) := by
  refine ⟨?_,fun i h => ⟨(change_old h).1.symm,(change_old h).2.symm⟩⟩
  change _ = ((change q k (pass q k)).1 k).1
  rw [change_at.1,(alter_info _).1]
  exact Prod.ext (same_size q k k) rfl

theorem Updated.on (h : D.Updated t k q x) :
    Live (alter (event q k)) (D.addr k) (((D.stack F k).d.snap x).active) := by
  intro i
  rw [(alter_info _).1]
  exact h.2.last.2 i

theorem Updated.rise (h : D.Updated t k q x)
    (u : Can (event q k))
    (w : (q.2.1 (k+1)).1.1 = D.width (k+1))
    (r : Holds (alter (event q k)) (D.width k) (D.addr k) (D.addr (k+1)) A)
    (g : (alter (event q k)).2.1 = turn (D.width k) (D.width (k+1)))
    (l : (alter (event q k)).2.2.1 = 2*t) :
    D.Updated t (k+1) q (A,x) := by
  have e : (pass q (k+1)).1 k = alter (event q k) := change_at.1
  have f : (pass q (k+1)).2 k = tabs (event q k) := change_at.2
  have v : (pass q (k+1)).1 (k+1) = remask (q.2.1 (k+1))
      (alive (alter (event q k)) (D.width (k+1))) := by
    rw [← w];exact change_last
  refine ⟨h.1.succ u,?_⟩
  rw [Shown]
  refine ⟨h.2.update (same q k),⟨by rw [e];exact r,by rw [e];exact g,by rw [e];exact l,?_⟩,
    same_size q (k+1) (k+1) |>.trans w,?_⟩
  · rw [f,e,tabs,r.size,show (event q k).2.1.2 = D.width (k+1) from w]
  · intro i
    rw [v]
    exact r.active (D.list k) (D.list (k+1)) h.on i

omit [DecidableEq F] in
theorem remask_read {v : Slab F} {a : Mem Bool}
    (r : Holds v (D.width k) (D.addr k) (D.addr (k+1)) A) :
    Holds (remask v a) (D.width k) (D.addr k) (D.addr (k+1)) A := ⟨r.size,r.value⟩

structure Raw (D : Scheme V) (k : ℕ) (y : Rack F) (M : Matrix V V F) : Prop where
  size : ∀ j ≤ k, (y.1 j).1.1 = D.width j
  reads : ∀ j < k, Holds (y.1 j) (D.width j) (D.addr j) (D.addr (j+1))
    (fun v i => M (D.low j i) (D.high j v))
  turnAt : ∀ j < k, (y.1 j).2.1 = turn (D.width j) (D.width (j+1))
  countAt : ∀ j < k, (y.1 j).2.2.1 = 0
  zeroAt : ∀ j < k, ∀ i, y.2 j i = 0

def start (b : ℕ) (y : Rack F) : Job F :=
  (((b,false,false),fun _ => (0,0)),y)

theorem Raw.load {M : Matrix V V F} (v : D.Raw k y M) (pos : 0 < b) :
    D.Updated 0 k (start b y) ((D.stack F k).load M (fun _ => true)) := by
  induction k with
  | zero =>
    refine ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),?_⟩
    rw [Shown]
    refine ⟨(same_size _ _ _).trans (v.size _ le_rfl),fun i => ?_⟩
    simp [pass,scan,origin,start,remask,stack,Tower.build,Tower.seed]
  | succ k ih =>
    have u := ih ⟨fun j e => v.size j (by omega),fun j e => v.reads j (by omega),
      fun j e => v.turnAt j (by omega),fun j e => v.countAt j (by omega),
      fun j e => v.zeroAt j (by omega)⟩
    have d := v.countAt k (Nat.lt_succ_self k)
    have c : Can (event (start b y) k) := by
      refine ⟨pos,?_,fun i hi => ?_⟩
      · change (y.1 k).2.2.1+2 ≤ 2*b
        omega
      · rw [show (event (start b y) k).2.2 i = 0 from v.zeroAt k (Nat.lt_succ_self k) i]
        exact Nat.zero_le _
    exact u.rise c (v.size _ le_rfl) (remask_read (v.reads k (Nat.lt_succ_self k))) (v.turnAt k (Nat.lt_succ_self k)) d

end

/-! Encoding a path of nonconstant depth, including its two central
vertices and both source vertices. A single mask edit erases both sources. -/
section

def named (D : Scheme V) (F : Type) [Field F] [DecidableEq F] (k : ℕ)
    (i j : D.R k) (p : (D.stack F k).T) : Picks :=
  lift k (D.picks F k p) (D.addr k i,D.addr k j)

variable {i j : D.R k} {p : (D.stack F k).T} {ps : Picks}

theorem named_last (a : Agree (k+1) ps (D.named F k i j p)) :
    ps k = (D.addr k i,D.addr k j) := by
  have h := a k (Nat.lt_succ_self _)
  simpa [named,lift] using h

theorem named_lower {i j : D.R (k+1)} {e f : D.R k} {p : (D.stack F k).T}
    (a : Agree (k+1+1) ps (D.named F (k+1) i j ((e,f),p))) :
    Agree (k+1) ps (D.named F k e f p) := by
  intro l hl
  have h := a l (by omega)
  simp only [named,lift,store_other _ _ hl.ne] at h
  exact h

theorem named_save {p' : Picks} (a : Agree k p' (D.picks F k p)) (i j : D.R k) :
    Agree (k+1) (store p' k (D.addr k i,D.addr k j)) (D.named F k i j p) :=
  a.lifted rfl

def orderJob (b t : ℕ) (ps : Picks) (y : Rack F) : Job F :=
  (((b,true,decide (t+1 = b)),ps),y)

def pending (b t : ℕ) := if t+1 = b then 0 else t+1

theorem pending_lt (h : t < b) : pending b t < b := by unfold pending;split <;> omega

theorem erase_zero {x : (D.stack F 0).M} (e f : D.R 0)
    (h : D.Shown t y 0 x) (a : ps 0 = (D.addr 0 e,D.addr 0 f)) :
    D.Updated (pending b t) 0 (orderJob b t ps y)
      ((D.stack F 0).d.commit x e f ()) := by
  refine ⟨fun _ j => (Nat.not_lt_zero _ j).elim,?_⟩
  rw [Shown]
  refine ⟨(same_size _ _ _).trans h.last.1,fun i => ?_⟩
  have l : (y.1 0).1.2 (D.addr 0 i) = x i := h.last.2 i
  change ((origin (orderJob b t ps y)).1 0).1.2 (D.addr 0 i) =
    UMP.Root.UnitStep.erase x e f i
  simp only [origin,orderJob,↓reduceIte,a,store_same,remask,off,UMP.Root.UnitStep.erase]
  by_cases u : i = e <;> by_cases v : i = f <;>
    simp [store, (D.list 0).inj.eq_iff,u,v,l]

theorem pivoted {i j : D.R (k+1)} {e f : D.R k} {p : (D.stack F k).T}
    (a : Agree (k+1+1) ps (D.named F (k+1) i j ((e,f),p))) :
    let q := orderJob b t ps y
    alter (event q k) =
      pivot (remask (y.1 k) ((pass q k).1 k).1.2) b (y.1 (k+1)).1.1
        (D.addr k e,D.addr k f) (D.addr (k+1) i,D.addr (k+1) j) (decide (t+1=b)) := by
  simp only [event,editing,alter,orderJob,↓reduceIte,named_last a,named_last (named_lower a)]

end

end Scheme
end

/-! Uniform cost of the full upward pass, with every address, mask
write and choice of the update flag accounted for. -/
section
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}
variable {k i b t n w : ℕ} {s : ℝ}
open Finset

theorem fixed_remask {z : X → Slab F} {a : X → Mem Bool} (u : Fixed F z)
    (v : Fixed F a) : Fixed F (fun i => remask (z i) (a i)) :=
  (u.fst.fst.pair v).pair u.snd

theorem fixed_origin : Fixed F (@origin F) := by
  have x := Fixed.var (X := Job F) (F := F)
  have v := x.snd.fst.get (Fixed.num 0)
  have p := x.fst.snd.get (.num 0)
  have mask := (v.fst.snd.put p.fst (.bit false)).put p.snd (.bit false)
  have g := x.fst.fst.snd.fst.branch mask (Fixed.bit true).empty
  exact (x.snd.fst.put (Fixed.num 0) (fixed_remask v g)).pair x.snd.snd

theorem fixed_editing {x : X → Job F} {j : X → ℕ} {y : X → Rack F}
    (u : Fixed F x) (l : Fixed F j) (v : Fixed F y) :
    Fixed F (fun i => editing (x i) (j i) (y i)) := by
  have n := l.inc (.num 1)
  have c := u.fst.fst.pair ((u.fst.snd.get l).pair (u.fst.snd.get n))
  have m := fixed_remask (u.snd.fst.get l) (v.fst.get l).fst.snd
  exact c.pair ((m.pair (u.snd.fst.get n).fst.fst).pair (u.snd.snd.get l))

theorem fixed_write {k : X → ℕ} {a : X → Rack F} {p : X → Slab F}
    {x : X → Slab F × Mem ℕ × Mem Bool} (n : Fixed F k) (v : Fixed F a)
    (g : Fixed F p) (u : Fixed F x) : Fixed F (fun i => write (k i) (a i) (p i) (x i)) :=
  ((v.fst.put n u.fst).put (n.inc (.num 1)) (fixed_remask g u.snd.snd)).pair
    (v.snd.put n u.snd.fst)

def work (s : ℝ) (x : Job F) (k : ℕ) := 1 + ∑ j ∈ range k, price s (event x j)

theorem work_budget {x : Job F} (u : Valid x k) : 1 ≤ work s x k := by
  exact le_add_of_nonneg_right (sum_nonneg (fun j h =>
    zero_le_one.trans (u j (mem_range.mp h)).budget))

theorem paid_pass (P : ProductSpec F s Thin) (hs : 2 ≤ s) (x : I → Job F)
    (n : I → ℕ) (v : ∀ i, Valid (x i) (n i)) :
    Paid F (fun i => (x i,n i)) (fun i => pass (x i) (n i))
      (fun i => work s (x i) (n i)) := by
  let T := fun i j => price s (event (x i) j)
  have h : Budget (fun i => work s (x i) (n i)) := fun i => work_budget (v i)
  apply Paid.amortized (s := fun i => pass (x i)) (n := n) (U := T) h
    (fun i j l => (v i j l).budget) 1 _ Paid.input.snd
  · exact Paid.input.fst.thenFixed fixed_origin h
  · let f := fun t : Tick n => (((x t.1,n t.1),t.2.val),pass (x t.1) t.2.val)
    have l : Budget (fun t : Tick n => T t.1 t.2.val) := fun t => (v _ _ t.2.isLt).budget
    have r := (fixed_editing Fixed.left.fst.fst Fixed.left.snd Fixed.right).paid f l (F := F)
    have e := r.seq (paid_edit P hs _ (fun t => v t.1 _ t.2.isLt))
    have a := Fixed.var (X := (((Job F × ℕ) × ℕ) × Rack F) × Slab F × Mem ℕ × Mem Bool)
      (F := F)
    have j := a.fst.fst.snd
    exact (Paid.input.pair e).thenFixed (fixed_write j a.fst.snd
      (a.fst.fst.fst.fst.snd.fst.get (j.inc (.num 1))) a.snd) l
  · intro i
    simp [T,work]

/-! Exact decomposition of the upward pass estimate. The only term
that can increase across many visits is a telescoping offset. -/
section
open Buffered (offset)
variable {x : Job F} {y : Rack F}

def span (b : ℕ) (y : Rack F) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, ((large b (y.1 j).1.1 (y.1 (j+1)).1.1:ℝ)+1)

def cursor (y : Rack F) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, offset (y.1 (j+1)).1.1 (y.2 j)

def products (s : ℝ) (b : ℕ) (y : Rack F) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, wideTime s (small b (y.1 j).1.1 (y.1 (j+1)).1.1)
    (large b (y.1 j).1.1 (y.1 (j+1)).1.1)

omit [Field F] [DecidableEq F] in
theorem cursor_nonneg (y : Rack F) (k : ℕ) : 0 ≤ cursor y k :=
  sum_nonneg (fun _ _ => Buffered.offset_nonneg ..)

theorem pass_at (x : Job F) (h : i < k) :
    (pass x k).2 i = tabs (event x i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (change x k (pass x k)).2 i = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with u | rfl
    · rw [(change_old u).2];exact ih u
    · exact change_at.2

theorem work_eq (s : ℝ) (x : Job F) (k : ℕ) :
    work s x k = 1+
      (span x.1.1.1 x.2 k+(cursor (pass x k) k-cursor x.2 k))*(2*x.1.1.1+1:ℝ)
      + (if x.1.1.2.2 then products s x.1.1.1 x.2 k else 0) := by
  have prod : (if x.1.1.2.2 then products s x.1.1.1 x.2 k else 0) =
      ∑ j ∈ range k, productCharge s x.1.1.1 (x.2.1 j).1.1 (x.2.1 (j+1)).1.1
        x.1.1.2.2 := by
    cases h : x.1.1.2.2 <;> simp [productCharge,products]
  unfold work span cursor
  rw [prod,← sum_sub_distrib,← sum_add_distrib,add_assoc, sum_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [same_size x k,pass_at x (mem_range.mp hi)]
  rfl

end

end

/-! Committing an observed path is a valid upward pass. The bound
for the loop therefore applies at each successful comparison. -/
section
variable {F V : Type} [Field F] [DecidableEq F]
namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

abbrev audit (D : Scheme V) (F : Type) [Field F] [DecidableEq F] :=
  Tower.Observed F D.R D.low D.high D.order

variable {ps : Picks} {x : (D.stack F k).M}
  {i j : D.R k} {p : (D.stack F k).T} {s : (D.stack F k).S}

set_option maxHeartbeats 800000 in
theorem Shown.commit (h : D.Shown t y k x) (le : t < b)
    (obs : D.audit F k x i j p s)
    (a : Agree (k+1) ps (D.named F k i j p)) :
    D.Updated (pending b t) k (orderJob b t ps y) ((D.stack F k).d.commit x i j p) := by
  induction k with
  | zero =>
    change Unit at p
    cases p
    exact erase_zero i j h (named_last a)
  | succ k ih =>
    change Panel (D.R (k+1)) (D.R k) F (D.stack F k).M at x
    change Stack.Path (D.R k) (D.stack F k).T at p
    change Registry (D.R k) (D.stack F k).S at s
    obtain ⟨A,x⟩ := x
    obtain ⟨⟨e,f⟩,p⟩ := p
    rw [Shown] at h
    have safe : CursorSafe (D.stack F k).d (D.order k) (A,x) i j ((e,f),p) := obs.1
    have below : D.audit F k x e f p s.2 := obs.2.2
    have passed := ih h.1 below (named_lower a)
    let q := orderJob b t ps y
    let v := event q k
    let M := remask (y.1 k) ((pass q k).1 k).1.2
    have low := h.2.1
    have size : (y.1 (k+1)).1.1 = D.width (k+1) := h.2.2.1
    have eq : alter v = pivot M b (D.width (k+1))
        (D.addr k e,D.addr k f) (D.addr (k+1) i,D.addr (k+1) j) (decide (t+1=b)) := by
      rw [← size];exact pivoted a
    have r : Holds M (D.width k) (D.addr k) (D.addr (k+1)) A := remask_read low.reads
    have dir : M.2.1 = turn M.1.1 (D.width (k+1)) := by rw [r.size];exact low.dir
    have new : Holds (alter v) (D.width k) (D.addr k) (D.addr (k+1))
        (correct (D.order k) A i j e f) := by
      rw [eq];exact r.pivot (D.list k) (D.list (k+1)) dir .. 
    have can : Can v := by
      refine ⟨Nat.zero_lt_of_lt le,?_,?_⟩
      · change (y.1 k).2.2.1+2 ≤ 2*b
        rw [low.pending];omega
      · rw [show v.2.1.2 = D.width (k+1) from size]
        apply ahead (D.list k) (D.list (k+1)) low.reads h.1.last.2 safe _ new passed.on
        rw [low.reads.size];exact low.cursors
    refine passed.rise can size new ?_ ?_
    · rw [eq];exact low.dir
    · rw [eq,pivot_count,show M.2.2.1 = 2*t from low.pending]
      by_cases he : t+1 = b <;> simp [he,pending]
      omega

end Scheme
end

/-! One central comparison and an optional commit. The counters record
the accepted paths, the unflushed ones and the completed flushes. -/
section
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}
variable {k i b t n w : ℕ} {s : ℝ}

abbrev Size := ℕ × ℕ
abbrev Counts := ℕ × ℕ × ℕ
abbrev Archive := Mem Picks
abbrev State (F : Type) := Counts × Rack F × Book × Archive
abbrev TrialInput (F : Type) := (Size × ℕ × ℕ) × State F

def increment (b : ℕ) (c : Counts) : Counts :=
  (c.1+1,Scheme.pending b c.2.1,if c.2.1+1 = b then c.2.2+1 else c.2.2)

structure Counted (b : ℕ) (c : Counts) : Prop where
  lt : c.2.1 < b
  eq : b*c.2.2 + c.2.1 = c.1
  cap : c.1 ≤ b*b

variable {c : Counts}

theorem Counted.next (h : Counted b c) (u : c.1 < b*b) : Counted b (increment b c) := by
  refine ⟨Scheme.pending_lt h.lt,?_,u⟩
  have := h.eq
  unfold increment Scheme.pending
  by_cases e : c.2.1+1 = b <;> simp [e,Nat.mul_add] <;> omega

theorem Counted.blocks (h : Counted b c) : c.2.2 ≤ b :=
  Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ c.2.1).trans
    (h.eq.le.trans h.cap)) (Nat.zero_lt_of_lt h.lt)

def awake (x : TrialInput F) :=
  let a := (x.2.2.1.1 x.1.1.1).1.2
  a x.1.2.1 && a x.1.2.2

def check (x : TrialInput F) :=
  if awake x then ask x.1.1.1 x.2.2.1.1 x.1.2.1 x.1.2.2 x.2.2.2.1
  else ((false,x.2.2.2.1),0)

def saved (x : TrialInput F) (r : Reply) : Picks :=
  store r.2.2 x.1.1.1 x.1.2

def reset (x : TrialInput F) (r : Reply) : Job F :=
  Scheme.orderJob x.1.1.2 x.2.1.2.1 (saved x r) x.2.2.1

def finishStep (x : TrialInput F) (r : Reply) : State F :=
  if r.1 then
    (increment x.1.1.2 x.2.1,pass (reset x r) x.1.1.1,r.2,
      store x.2.2.2.2 x.2.1.1 (saved x r))
  else
    (x.2.1,x.2.2.1,r.2,x.2.2.2.2)

def running (x : TrialInput F) := x.2.1.1 < x.1.1.2*x.1.1.2

def step (x : TrialInput F) : State F :=
  if x.2.1.1 < x.1.1.2*x.1.1.2 then finishStep x (check x).1 else x.2

def Prepared (x : TrialInput F) :=
  running x → (check x).1.1 = true → Valid (reset x (check x).1) x.1.1.1

def openPrice (s : ℝ) (x : TrialInput F) :=
  1 + ((check x).2:ℝ) +
  (if (check x).1.1 then work s (reset x (check x).1) x.1.1.1 else 0)

def stepFee (s : ℝ) (x : TrialInput F) :=
  if x.2.1.1 < x.1.1.2*x.1.1.2 then openPrice s x else 1

theorem open_le {x : TrialInput F} (h : (check x).1.1 = true →
    Valid (reset x (check x).1) x.1.1.1) :
    1+((check x).2:ℝ) ≤ openPrice s x := by
  apply le_add_of_nonneg_right
  split
  next e => exact zero_le_one.trans (work_budget (h e))
  · exact le_rfl

theorem Prepared.bound {x : TrialInput F} (h : Prepared x) : 1 ≤ stepFee s x := by
  unfold stepFee;split
  next yes => exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (open_le (h yes))
  · exact le_rfl

end

end NR53.Ladder
