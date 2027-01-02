import NR53.LadRound
import NR53.LadRange

/-! Central pairs have disjoint endpoints. Their colors remain the
original IDs until they are inspected, so a separate top-level data
structure for class merges is unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack

section
variable {F V : Type} [Field F] [DecidableEq F]
namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

section

def disjoint {R : Type} (i : R) (qs : List (R × R)) :=
  ∀ p ∈ qs, i ≠ p.1 ∧ i ≠ p.2

inductive Apart {R : Type} : List (R × R) → Prop where
  | nil : Apart []
  | cons {i j : R} {qs : List (R × R)} (ne : i ≠ j)
      (left : disjoint i qs) (right : disjoint j qs) (rest : Apart qs) :
      Apart ((i,j)::qs)

def Fresh {R : Type} (c : R → R) (qs : List (R × R)) :=
  ∀ p ∈ qs, c p.1 = p.1 ∧ c p.2 = p.2

variable {R S T : Type} {q : Engine R S T} {i j : R} {qs : List (R × R)}
  {r : Registry R S}

theorem Fresh.next [DecidableEq R] (u : Fresh r.1 ((i,j)::qs)) (d : Apart ((i,j)::qs))
    (q : Engine R S T) : Fresh (openPair q i j r).state.1 qs := by
  have v : Fresh r.1 qs := fun p h => u _ (List.mem_cons_of_mem _ h)
  have e : r.1 j = j := (u _ List.mem_cons_self).2
  unfold openPair
  split
  · dsimp only
    split
    · exact v
    · intro p hp
      cases d with
      | cons _ _ front _ =>
        have t := front _ hp
        simp [combine,(v _ hp).1,(v _ hp).2,e,t.1.symm,t.2.symm]
  · exact v

def addrPair (D : Scheme V) (k : ℕ) (p : D.R k × D.R k) :=
  (D.addr k p.1,D.addr k p.2)

def arg (D : Scheme V) (b k : ℕ) (i j : D.R k) (y : State F) : TrialInput F :=
  (((k,b),D.addrPair k (i,j)),y)

structure Represents (D : Scheme V) (b k : ℕ) (y : State F) (x : (D.stack F k).M)
    (s : Registry (D.R k) (D.stack F k).S) : Prop where
  counters : Counted b y.1
  data : D.Shown y.1.2.1 y.2.1 k x
  mark : D.colors F k y.2.2.1.1 s.2

variable {x : (D.stack F k).M} {c : Registry (D.R k) (D.stack F k).S}
  {v : State F} {a z' : D.R k}

theorem Represents.opened (u : D.Represents b k v x c) (diff : c.1 a ≠ c.1 z') :
    let e := openPair ((D.stack F k).d.snap x) a z' c
    let t := D.arg b k a z' v
    let r := check t
    D.colors F k r.1.2.1 e.state.2 ∧ r.1.1 = e.out.isSome ∧
      (∀ p, e.out = some p → Agree (k+1) (saved t r.1) (D.named F k a z' p)) ∧
      r.2 ≤ 20*(2*b+1)*e.visits := by
  let m := (D.stack F k).d.snap x
  have on := u.data.last.2
  have act : awake (D.arg b k a z' v) = true ↔ m.active a = true ∧ m.active z' = true := by
    simp only [awake,arg,addrPair,on a,on z',Bool.and_eq_true];rfl
  dsimp only
  by_cases l : m.active a = true ∧ m.active z' = true
  · have yes : m.active a = true ∧ m.active z' = true ∧ c.1 a ≠ c.1 z' :=
      ⟨l.1,l.2,diff⟩
    obtain ⟨ans,cost⟩ := u.data.serves u.counters.lt.le a z' v.2.2.1 c.2 l.1 l.2 u.mark
    have h := act.mpr l
    rw [openPair,ite_eq_left yes,check,ite_eq_left h]
    dsimp only
    split
    next p he =>
      refine ⟨ans.state,ans.flag.trans (by rw [he]),?_,cost⟩
      intro t e
      cases e
      exact named_save (ans.pathAt p he) _ _
    next he =>
      exact ⟨ans.state,ans.flag.trans (by rw [he]),fun _ e => by contradiction,cost⟩
  · have no : ¬(m.active a = true ∧ m.active z' = true ∧ c.1 a ≠ c.1 z') :=
      fun e => l ⟨e.1,e.2.1⟩
    rw [openPair,ite_eq_right no,check,ite_eq_right (mt act.mp l)]
    exact ⟨u.mark,rfl,fun _ e => by contradiction,Nat.zero_le _⟩

end

/-! The accepted paths are stored in order, with a bound enforced
before every attempt. The prefix may end in the middle of a full sweep. -/
section

abbrev Word (D : Scheme V) (F : Type) [Field F] [DecidableEq F] (k : ℕ) :=
  Stack.Path (D.R k) (D.stack F k).T

def names (D : Scheme V) (F : Type) [Field F] [DecidableEq F] (k : ℕ)
    (u : D.Word F k) := D.named F k u.1.1 u.1.2 u.2

structure Collected (D : Scheme V) (k : ℕ) (p : List (D.Word F k)) (u v : State F) :
    Prop where
  used : v.1.1 = u.1.1 + p.length
  keep : Agree u.1.1 v.2.2.2 u.2.2.2
  read : ∀ i (h : i < p.length),
    Agree (k+1) (v.2.2.2 (u.1.1+i)) (D.names F k p[i])

variable {u v w : State F} {p : List (D.Word F k)}

theorem Collected.nil (u : State F) : D.Collected k [] u u :=
  ⟨rfl,fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Collected.skip (h : D.Collected k p v w) (count : v.1.1 = u.1.1)
    (storeEq : v.2.2.2 = u.2.2.2) : D.Collected k p u w := by
  exact ⟨by rw [← count];exact h.used,by rw [← count,← storeEq];exact h.keep,
    fun i e => by rw [← count];exact h.read i e⟩

theorem Collected.prepend {q : D.Word F k} {a : Picks}
    (h : D.Collected k p v w) (count : v.1.1 = u.1.1+1)
    (storeEq : v.2.2.2 = store u.2.2.2 u.1.1 a)
    (read : Agree (k+1) a (D.names F k q)) : D.Collected k (q::p) u w := by
  refine ⟨by rw [h.used,count,List.length_cons];omega,?_,?_⟩
  · intro i hi
    rw [h.keep i (by omega),storeEq,store_other _ _ hi.ne]
  · intro i l
    cases i with
    | zero =>
      change Agree (k+1) (w.2.2.2 u.1.1) (D.names F k q)
      rw [h.keep u.1.1 (by omega),storeEq,store_same];exact read
    | succ i =>
      rw [List.getElem_cons_succ,show u.1.1+(i+1) = v.1.1+i by omega]
      exact h.read i (by simpa using l)

abbrev cut (D : Scheme V) (b k : ℕ) (w : State F) (p : List (D.Word F k)) :=
  p.take (b*b-w.1.1)

theorem cut_full (eq : b*b ≤ u.1.1) : D.cut b k u p = [] := by
  simp [cut,Nat.sub_eq_zero_of_le eq]

theorem cut_succ {q : D.Word F k} (lt : u.1.1 < b*b) (e : v.1.1 = u.1.1+1) :
    D.cut b k u (q::p) = q::D.cut b k v p := by
  unfold cut
  rw [show b*b-u.1.1 = b*b-v.1.1+1 by omega];rfl

end

/-! The loop invariant after a single open center. The charge records
its actual query. On success the stack update and the extension of the
path list use exactly the same saved indices. -/
section
variable {x : (D.stack F k).M} {c : Registry (D.R k) (D.stack F k).S}
  {i j : D.R k} {v : State F} {s : ℝ} {u : Sweep F} {a l : ℕ}
  {p : (D.stack F k).T} {ans : Stack.Answer (Registry (D.R k) (D.stack F k).S)
    (D.stack F k).T}

def Due (D : Scheme V) (s : ℝ) (b k : ℕ) (u : Sweep F) (a : ℕ)
    (m : ℕ) (x : (D.stack F k).M) (c : Registry (D.R k) (D.stack F k).S) :=
  Safe u (a+1) ∧ Metered s u a (a+1) m ∧ D.Represents b k (calcAt u (a+1)) x c

theorem Represents.peek (h : D.Represents b k (calcAt u a) x c)
    (size : u.1 = (k,b)) (atPair : u.2.1.2 a = D.addrPair k (i,j))
    (diff : c.1 i ≠ c.1 j)
    (op : openPair ((D.stack F k).d.snap x) i j c = ans) :
    let r := check (attempt u a)
    D.colors F k r.1.2.1 ans.state.2 ∧ r.1.1 = ans.out.isSome ∧
      (∀ p, ans.out = some p → Agree (k+1)
        (saved (attempt u a) r.1) (D.named F k i j p)) ∧
      r.2 ≤ 20*(2*u.1.2+1)*ans.visits := by
  have e : attempt u a = D.arg b k i j (calcAt u a) := by
    simp only [attempt,argAt,arg,size,atPair]
  rw [e,size,← op]
  exact h.opened diff

theorem Represents.miss (h : D.Represents b k (calcAt u a) x c)
    (size : u.1 = (k,b)) (atPair : u.2.1.2 a = D.addrPair k (i,j))
    (diff : c.1 i ≠ c.1 j)
    (op : openPair ((D.stack F k).d.snap x) i j c = ans)
    (miss : ans.out = none) (l : (calcAt u a).1.1 < b*b) (h₀ : Safe u a) :
    D.Due s b k u a ans.visits x ans.state ∧ (calcAt u (a+1)).1.1 = (calcAt u a).1.1 ∧
      (calcAt u (a+1)).2.2.2 = (calcAt u a).2.2.2 := by
  obtain ⟨mark,flag,_,cost⟩ := h.peek size atPair diff op
  rw [miss,Option.isSome_none] at flag
  have live : running (attempt u a) := by
    change (calcAt u a).1.1 < u.1.2*u.1.2
    rw [size];exact l
  have value : calcAt u (a+1) = ((calcAt u a).1,(calcAt u a).2.1,
      (check (attempt u a)).1.2,(calcAt u a).2.2.2) := by
    unfold running at live
    rw [more,step,ite_eq_left live,finishStep,ite_eq_right (by simp [flag])]
  refine ⟨⟨h₀.next (fun _ d => by simp [flag] at d),Metered.one live cost,?_⟩,?_,?_⟩
  · rw [value];exact ⟨h.counters,h.data,mark⟩
  · rw [value]
  · rw [value]

theorem Represents.hit (h : D.Represents b k (calcAt u a) x c)
    (size : u.1 = (k,b)) (atPair : u.2.1.2 a = D.addrPair k (i,j))
    (diff : c.1 i ≠ c.1 j)
    (op : openPair ((D.stack F k).d.snap x) i j c = ans)
    (hit : ans.out = some p) (obs : D.audit F k x i j p ans.state.2)
    (l : (calcAt u a).1.1 < b*b) (h₀ : Safe u a) :
    D.Due s b k u a ans.visits ((D.stack F k).d.commit x i j p) ans.state ∧
      (calcAt u (a+1)).1.1 = (calcAt u a).1.1+1 ∧
      ∃ ps, (calcAt u (a+1)).2.2.2 = store (calcAt u a).2.2.2 (calcAt u a).1.1 ps ∧
        Agree (k+1) ps (D.named F k i j p) := by
  obtain ⟨mark,flag,read,cost⟩ := h.peek size atPair diff op
  rw [hit,Option.isSome_some] at flag
  have live : running (attempt u a) := by
    change (calcAt u a).1.1 < u.1.2*u.1.2
    rw [size];exact l
  let ps := saved (attempt u a) (check (attempt u a)).1
  have g := h.data.commit h.counters.lt obs (read p hit)
  have sz : (attempt u a).1.1 = (k,b) := size
  have ready : Prepared (attempt u a) := by
    intro _ _
    rw [reset,sz]
    exact g.1
  refine ⟨⟨h₀.next ready,Metered.one live cost,?_⟩,?_,ps,?_,read _ hit⟩
  all_goals
    unfold running at live
    rw [more,step,ite_eq_left live,finishStep,ite_eq_left flag,reset,sz]
  exact ⟨h.counters.next l,g.2,mark⟩
  rfl

/-! A prefix of the audited mathematical sweep is precisely the output
of the packed arithmetic loop. It includes the whole sweep if fewer
than the quota of paths exist. -/
section

abbrev Center (D : Scheme V) (k : ℕ) := D.R k × D.R k
abbrev Log (D : Scheme V) (F : Type) [Field F] [DecidableEq F] (k : ℕ) :=
  Run (D.R k) (D.stack F k).S (D.stack F k).T (D.stack F k).M

def Lists (D : Scheme V) (k : ℕ) (v : Picks) (a : ℕ) (qs : List (D.Center k)) :=
  ∀ i (h : i < qs.length), v (a+i) = D.addrPair k qs[i]

structure Result (D : Scheme V) (s : ℝ) (b k : ℕ) (u : Sweep F)
    (a l : ℕ) (r : D.Log F k) : Prop where
  ok : Safe u l
  fee : Metered s u a l r.visits
  endAt : ∃ x c, D.Represents b k (calcAt u l) x c
  exact : D.Collected k (D.cut b k (calcAt u a) r.pivots) (calcAt u a) (calcAt u l)

variable {r : D.Log F k} {qs : List (D.Center k)} {addr : Picks}

theorem Lists.head (h : D.Lists k addr a ((i,j)::qs)) : addr a = D.addrPair k (i,j) :=
  h 0 (by simp)

theorem Lists.tail (h : D.Lists k addr a ((i,j)::qs)) : D.Lists k addr (a+1) qs := by
  intro t e
  rw [show a+1+t = a+(t+1) by omega]
  exact h (t+1) (by simpa using e)

theorem Apart.out (h : Apart ((i,j)::qs)) (f : Fresh c.1 ((i,j)::qs))
    (op : openPair ((D.stack F k).d.snap x) i j c = ans) :
    c.1 i ≠ c.1 j ∧ Apart qs ∧ Fresh ans.state.1 qs := by
  have w := Fresh.next (r := c) f h ((D.stack F k).d.snap x)
  rw [op] at w
  cases h with
  | cons ne _ _ t =>
    have l := f _ List.mem_cons_self
    exact ⟨by simpa [show c.1 i = i from l.1,show c.1 j = j from l.2] using ne,t,w⟩

theorem when_full (h : D.Represents b k (calcAt u a) x c) (size : u.1 = (k,b))
    (cap : ¬(calcAt u a).1.1 < b*b) (ok : Safe u a) (n : ℕ) (r : D.Log F k) :
    D.Result s b k u a (a+n) r := by
  have e := le_of_not_gt cap
  obtain ⟨valid,eq,fee⟩ := full (s := s) ok (by rw [size]; exact e) n r.visits
  refine ⟨valid,fee,⟨x,c,by rw [eq];exact h⟩,?_⟩
  rw [cut_full e,eq]
  exact Collected.nil _

set_option maxHeartbeats 600000 in
theorem exact_loop (log : Audit (D.stack F k).d (D.audit F k) qs x c r)
    (order : Apart qs) (fresh : Fresh c.1 qs) (size : u.1 = (k,b))
    (data : D.Lists k u.2.1.2 a qs) (start : D.Represents b k (calcAt u a) x c)
    (ok : Safe u a) : D.Result s b k u a (a+qs.length) r := by
  induction log generalizing a with
  | done m s =>
    exact ⟨ok,Metered.refl,⟨_,_,start⟩,by simp [cut];exact Collected.nil _⟩
  | @miss i j qs x c z ans op miss _ ih =>
    by_cases lt : (calcAt u a).1.1 < b*b
    · obtain ⟨d,t,h⟩ := Apart.out order fresh op
      obtain ⟨g,eq,keep⟩ := start.miss (s := s) size data.head d op miss lt ok
      obtain ⟨e,f,r,v⟩ := ih t h data.tail g.2.2 g.1
      rw [List.length_cons,show a+(qs.length+1) = a+1+qs.length by omega]
      refine ⟨e,g.2.1.trans f,r,?_⟩
      unfold cut at v
      rw [eq] at v
      exact v.skip eq keep
    · exact when_full start size lt ok _ _
  | @hit i j p qs x c z ans op hit _ obs _ ih =>
    by_cases lt : (calcAt u a).1.1 < b*b
    · obtain ⟨d,t,h⟩ := Apart.out order fresh op
      obtain ⟨g,eq,ps,keep,read⟩ := start.hit (s := s) size data.head d op hit obs lt ok
      obtain ⟨e,f,r,v⟩ := ih t h data.tail g.2.2 g.1
      rw [List.length_cons,show a+(qs.length+1) = a+1+qs.length by omega]
      refine ⟨e,g.2.1.trans f,r,?_⟩
      dsimp only
      rw [cut_succ lt eq]
      exact v.prepend eq keep read
    · exact when_full start size lt ok _ _

end

end

end Scheme
end

/-! One initial table of distinct class names suffices at every level.
Each subsequent class edit updates only its own logical version. -/
section
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}
variable {k i b t n w : ℕ} {s : ℝ}

abbrev Initial (F : Type) := (Size × ℕ × ListData) × Rack F
abbrev Output := ℕ × Archive

def blank (w : ℕ) : Book :=
  (fun _ => tab 0 w id,fun _ => (0,0))

def boot (u : Initial F) : Sweep F :=
  (u.1.1,u.1.2.2,(0,0,0),pass (Scheme.start u.1.1.2 u.2) u.1.1.1,
    blank u.1.2.1,fun _ _ => (0,0))

def output (x : State F) : Output := (x.1.1,x.2.2.2)
def run (u : Initial F) := output (stops (boot u))

def effort (s : ℝ) (u : Initial F) :=
  (u.1.2.1:ℝ)+work s (Scheme.start u.1.1.2 u.2) u.1.1.1 + traceCost s (boot u)

structure Ready (u : Initial F) : Prop where
  init : Valid (Scheme.start u.1.1.2 u.2) u.1.1.1
  ok : Safe (boot u) (boot u).2.1.1

theorem trace_pos {u : Sweep F} (h : Safe u u.2.1.1) : 1 ≤ traceCost s u :=
  le_add_of_nonneg_right h.budget

theorem paid_run (P : ProductSpec F s Thin) (hs : 2 ≤ s) (x : I → Initial F)
    (h : ∀ i, Ready (x i)) :
    Paid F x (fun i => run (x i)) (fun i => effort s (x i)) := by
  let T := fun i => effort s (x i)
  have w (i : I) : 1 ≤ work s (Scheme.start (x i).1.1.2 (x i).2) (x i).1.1.1 :=
    work_budget (h i).init
  have t (i : I) : 1 ≤ traceCost s (boot (x i)) := trace_pos (h i).ok
  have g (i : I) : 0 ≤ ((x i).1.2.1:ℝ) := by positivity
  have u : Budget T := by intro i; unfold T effort;linarith [w i,t i,g i]
  have a := Paid.input (F := F) (a := x) (T := T)
  have z := Fixed.var (X := Initial F) (F := F)
  have m := (z.fst.snd.fst.payTab (Fixed.num 0) Fixed.right x u
    (fun i => by unfold T effort;linarith [w i,t i]))
  have names := m.thenFixed (Fixed.var.empty.pair
    (((Fixed.num 0).pair (Fixed.num 0)).empty)) u
  have n := (Fixed.num (X := Initial F) (F := F) 0)
  have c := n.pair (n.pair n)
  have j : Fixed F (fun i : Initial F => Scheme.start i.1.1.2 i.2) :=
    ((z.fst.fst.snd.pair ((Fixed.bit false).pair (Fixed.bit false))).pair
      (n.pair n).empty).pair z.snd
  have r := ((j.pair z.fst.fst.fst).paid x u).seq
    ((paid_pass P hs _ _ (fun i => (h i).init)).mono
      (fun i => by unfold T effort;linarith [t i,g i]))
  have b : Paid F x (fun i => boot (x i)) T :=
    a.fst.fst.pair (a.fst.snd.snd.pair ((c.paid x u).pair
      (r.pair (names.pair ((n.pair n).empty.empty.paid x u)))))
  have y := b.seq ((paid_loop P hs _ (fun i => (h i).ok)).mono
    (fun i => by unfold T effort;linarith [w i,g i]))
  exact y.fst.fst.pair y.snd.snd.snd

end

/-! Peak credit over a sweep. The sum of cursor displacements is at
most the area. There are at most b² commits and b product flushes. -/
section
variable {F V : Type} [Field F] [DecidableEq F]
namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

section
open Finset
variable {x : (D.stack F k).M} {v : State F} {s : ℝ}

def area (D : Scheme V) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (D.width i:ℝ)*D.width (i+1)

def side (D : Scheme V) (b k : ℕ) : ℝ :=
  ∑ i ∈ range k, ((large b (D.width i) (D.width (i+1)):ℝ)+1)

def productBill (D : Scheme V) (s : ℝ) (b k : ℕ) : ℝ :=
  ∑ i ∈ range k, wideTime s (small b (D.width i) (D.width (i+1)))
    (large b (D.width i) (D.width (i+1)))

def peak (D : Scheme V) (s : ℝ) (b k : ℕ) : ℝ :=
  ((b:ℝ)*b)*(1 + D.side b k*(2*b+1:ℝ)) + D.area k*(2*b+1:ℝ) + b*D.productBill s b k

theorem side_nonneg (D : Scheme V) (b k : ℕ) : 0 ≤ D.side b k :=
  sum_nonneg fun _ _ => by positivity

theorem productBill_nonneg (D : Scheme V) (s : ℝ) (b k : ℕ) : 0 ≤ D.productBill s b k :=
  sum_nonneg fun _ _ => by unfold wideTime; positivity

theorem Shown.widths (h : D.Shown t y k x) (i : ℕ) (l : i ≤ k) :
    (y.1 i).1.1 = D.width i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h.last.1
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le l with u|e
    · rw [Shown] at h
      exact ih h.1 (by omega)
    · subst i;exact h.last.1

theorem Shown.cursors (h : D.Shown t y k x) (i : ℕ) (l : i < k) :
    y.2 i = heads (y.1 i) (D.width i) (D.width (i+1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Shown] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with u|e
    · exact ih h.1 u
    · subst i;exact h.2.1.cursors

theorem Shown.cursor_le (h : D.Shown t y k x) : cursor y k ≤ D.area k := by
  apply sum_le_sum
  intro i l
  have u := mem_range.mp l
  rw [h.widths _ u,h.cursors _ u,mul_comm]
  exact offset_bound .. 

omit [Field F] [DecidableEq F] in
theorem prices_eq (h : ∀ i ≤ k, (y.1 i).1.1 = D.width i) :
    span b y k = D.side b k ∧ products s b y k = D.productBill s b k := by
  constructor <;> apply sum_congr rfl <;> intro i g <;>
    rw [h _ (mem_range.mp g).le,h _ (mem_range.mp g)]

theorem spent_le (u : Counted b v.1) (h : D.Shown v.1.2.1 v.2.1 k x) :
    spent s b k v ≤ D.peak s b k := by
  obtain ⟨a,c⟩ := prices_eq (b := b) (s := s) h.widths
  unfold spent peak
  rw [a,c]
  have hb : (v.1.1:ℝ) ≤ (b:ℝ)*b := by exact_mod_cast u.cap
  have hc : (v.1.2.2:ℝ) ≤ b := by exact_mod_cast u.blocks
  have := D.side_nonneg b k
  have := D.productBill_nonneg s b k
  have := h.cursor_le
  gcongr

end

/-! From an audited sweep to the actual arithmetic loop, at any depth.
The result records the first b² successful paths or all paths if fewer. -/
section
variable {u : Initial F} {M : Matrix V V F} {qs : List (D.Center k)}
  {r : D.Log F k} {s : ℝ}

structure Input (D : Scheme V) (k b : ℕ) (u : Initial F) (M : Matrix V V F)
    (qs : List (D.Center k)) : Prop where
  dims : u.1.1 = (k,b)
  positive : 0 < b
  enough : ∀ i < k, D.width i ≤ u.1.2.1
  raw : D.Raw k u.2 M
  length : qs.length = u.1.2.2.1
  listed : D.Lists k u.1.2.2.2 0 qs
  apart : Apart qs

abbrev starting (D : Scheme V) (k : ℕ) (M : Matrix V V F) :=
  (D.stack F k).load M (fun _ => true)

def Proof (D : Scheme V) (k : ℕ) (M : Matrix V V F) (qs : List (D.Center k))
    (r : D.Log F k) :=
  Audit (D.stack F k).d (D.audit F k) qs (D.starting k M) (id,(D.stack F k).d.init) r

structure Records (D : Scheme V) (k b : ℕ) (out : Output)
    (p : List (D.Word F k)) : Prop where
  count : out.1 = (p.take (b*b)).length
  entry : ∀ i (h : i < (p.take (b*b)).length),
    Agree (k+1) (out.2 i) (D.names F k (p.take (b*b))[i])

theorem initial_colors (D : Scheme V) {w : ℕ} (g : ∀ i < k, D.width i ≤ w) :
    D.colors F k (blank w).1 (D.stack F k).d.init := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [colors]
    refine ⟨fun i => ?_,ih (fun i e => g i (by omega))⟩
    change tab 0 w id (D.addr k i) = D.addr k i
    exact tab_in 0 id (((D.list k).lt i).trans_le (g k (by omega)))

theorem Input.initial (v : D.Input k b u M qs) :
    D.Represents b k (boot u).2.2 (D.starting k M) (id,(D.stack F k).d.init) := by
  refine ⟨⟨v.positive,by simp [boot],Nat.zero_le _⟩,?_,D.initial_colors v.enough⟩
  simp only [boot,v.dims];exact (v.raw.load v.positive).2

theorem Input.finish (v : D.Input k b u M qs) (a : D.Proof k M qs r) :
    D.Result s b k (boot u) 0 (boot u).2.1.1 r := by
  change D.Result s b k _ 0 u.1.2.2.1 _
  have e : u.1.2.2.1 = 0+qs.length := by rw [v.length,Nat.zero_add]
  rw [e]
  exact exact_loop a v.apart (fun _ _ => ⟨rfl,rfl⟩) v.dims v.listed v.initial
    (fun _ h => (Nat.not_lt_zero _ h).elim)

theorem Input.ready (v : D.Input k b u M qs) (a : D.Proof k M qs r) : Ready u := by
  refine ⟨?_,(v.finish (s := 2) a).ok⟩
  rw [v.dims]
  exact (v.raw.load v.positive).1

theorem Input.records (v : D.Input k b u M qs) (a : D.Proof k M qs r) :
    D.Records k b (run u) r.pivots := by
  have z := (v.finish (s := 2) a).exact
  have e : (calcAt (boot u) 0).1.1 = 0 := rfl
  refine ⟨?_,fun i l => ?_⟩
  · change (calcAt (boot u) (boot u).2.1.1).1.1 = _
    simpa only [cut,e,Nat.zero_add,Nat.sub_zero] using z.used
  · have l' : i < (D.cut b k (calcAt (boot u) 0) r.pivots).length := l
    have h := z.read i l'
    rw [e,Nat.zero_add] at h
    exact h

end

end Scheme
end

end NR53.Ladder
