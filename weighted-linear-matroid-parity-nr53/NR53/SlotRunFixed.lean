import NR53.SlotRunGrow
import NR53.SlotRunToken
import NR53.SlotRunRoots

/-! One compact transition, including the case where a live but nonpivot axis keeps its selector chain. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def actToken (u : Token) (a j o s : ℕ) (same mixed : Bool) : Token :=
  if u.head.1 || mixed then
    if decide (a = j) && u.head.1 && same then
      if mixed then u.grow (s+1) o else u
    else Token.first (true,s,0)
  else Token.first (false,u.head.2.1,if a = j then u.head.2.2 else a)

def balanced (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (o j : ℕ) :=
  let y := (event x p tip o).bind.1
  decide (y.before j = y.after j)

theorem keeps (p : ℕ) (tip : Mem ℕ) (o : ℕ) (e : j < x.width) :
    (event x p tip o).bind.1.stays j =
      (decide (point x o j = j) && (act x p tip o (point x o j)).head.1 && balanced x p tip o j) := by
  rw [Survey.stays,old_eq p tip o e,live_eq p tip o e]
  by_cases r : point x o j = j
  · rw [r];rfl
  rw [decide_eq_false r]
  rfl

set_option maxHeartbeats 1500000 in
theorem changed (g : Nested x) (h : o < x.count) (e : j < x.width)
    (l : touches x o j = true) {u : Token}
    (t : Models x o (headAt x o j) u (act x p tip o (headAt x o j))) :
    Models x (o+1) j
      (actToken u (headAt x o j) j o (loc x o j) (balanced x p tip o j)
        ((event x p tip o).bind.1.mixed j))
      (act x p tip (o+1) j) := by
  let y := event x p tip o
  have s : y.bind.1.old j = headAt x o j := (old_eq p tip o e).trans (ite_eq_left l)
  have r : y.bind.source j = act x p tip o (headAt x o j) := by rw [Bind.source,s]
  have w : y.bind.1.stays j =
      (decide (headAt x o j = j) && u.head.1 && balanced x p tip o j) := by
    rw [t.head];exact (keeps p tip o e).trans (by rw [point,ite_eq_left l])
  have d : y.bind.idx j = loc x o j := idx_eq _ _ _ _ _
  rw [epoch p tip e l]
  change Models x (o+1) j
    (actToken u (headAt x o j) j o (loc x o j) (balanced x p tip o j) (y.bind.1.mixed j))
    (y.bind.change y.bind.tables j)
  simp only [actToken,Bind.change,Restitch.large,↓reduceIte,Bind.bigger,r,← t.head,Bind.asPair,s,w,d]
  split
  · split
    next h₀ =>
      have v : headAt x o j = j := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
        ((Bool.and_eq_true _ _ |>.mp h₀).1)).1
      rw [v] at t
      split
      next h₁ =>
        have z := ((check_clash p tip g h e).1 h₁).1
        exact t.grow g h e z.symm v
      exact t.keep g h e
    exact Models.first _ _ _ _
  exact Models.first _ _ _ _

/-! Use one binary search followed by a single prefix query to read an inherited selector. -/
section

def memberAt (x : Refill.File F) (u : Token) (i k : ℕ) :=
  if decide (k < u.size) then touches x (u.chain k) i else true

def level (x : Refill.File F) (u : Token) (i : ℕ) :=
  Bisect.boundary (memberAt x u i) u.size

def selectorAt (q : Cache F) (j : ℕ) (u : Token) (i k : ℕ) :=
  if decide (i < q.1.1.1.width) && decide (k < u.size) then
    if k = 0 ∨ (prefixAt q i (u.chain k)).1.1 ≠ j then (k,loc q.1.1.1 (u.chain k) j)
    else zeroSel
  else zeroSel

def selector (q : Cache F) (j : ℕ) (u : Token) (i : ℕ) :=
  selectorAt q j u i (level q.1.1.1 u i)

def expand (q : Cache F) (j : ℕ) (u : Token) : Slot :=
  (u.1,u.size,selector q j u)

theorem level_spec (x : Refill.File F) (u : Token) (i : ℕ) :
    let k := level x u i
    k ≤ u.size ∧ (k < u.size → touches x (u.chain k) i = true) ∧
      (0 < k → touches x (u.chain (k-1)) i ≠ true) := by
  intro k
  obtain ⟨b,l,r⟩ := Bisect.spec (show memberAt x u i u.size = true by simp [memberAt])
  change k ≤ u.size at b
  refine ⟨b,?_,?_⟩
  · intro h
    have y : memberAt x u i k = true := l
    rwa [memberAt,ite_eq_left (decide_eq_true h)] at y
  intro h
  have y : memberAt x u i (k-1) = false := r h
  rw [memberAt,ite_eq_left (decide_eq_true (by omega : k-1 < u.size))] at y
  rw [y];decide

namespace Models
variable {u : Token} {w : Slot} (r₀ : Models x o j u w)
include r₀

theorem selector_eq (g : Good x v) (h : o ≤ x.count) (i : ℕ) :
    selector (cache x v) j u i = w.table i := by
  let k := level x u i
  obtain ⟨b,l,t⟩ := level_spec x u i
  change k ≤ u.size at b
  change (if decide (i < x.width) && decide (k < u.size) then
    if k = 0 ∨ (prefixAt (cache x v) i (u.chain k)).1.1 ≠ j then (k,loc x (u.chain k) j)
    else zeroSel
    else zeroSel) = _
  by_cases e : i < x.width
  · by_cases s : k < u.size
    · rw [ite_eq_left (by simp [e,s]),g.prefix_value e ((r₀.clock _ s).1.le.trans h),
        r₀.found k s i e (l s) t]
      rfl
    rw [ite_eq_right (by simp [s])]
    have a := b.eq_of_not_lt s
    exact (r₀.absent _ (fun _ => a ▸ (show 0 < k → touches x (u.chain (k-1)) i ≠ true from t))).symm
  rw [ite_eq_right (by simp [e])]
  exact (r₀.absent i (fun v => (e v).elim)).symm

theorem expanded (g : Good x v) (h : o ≤ x.count) : expand (cache x v) j u = w :=
  Prod.ext r₀.roots (Prod.ext r₀.size (funext (r₀.selector_eq g h)))

end Models

end

/-! An axis and its current pivot refer to the same most recent installation, including the empty history case. -/
theorem untouched (g : Roots x) (e : i < x.width) (h : o ≤ x.count)
    (d : Fast.depth x i o = 0) : Fast.depth x (x.root i) o = 0 := by
  induction o with
  | zero => rfl
  | succ o ih =>
    have s : touches x o i ≠ true := by
      intro z
      rw [depth_add z] at d
      omega
    rw [depth_skip s] at d
    rw [depth_skip (mt (g.together o h i e) s),ih (Nat.le_of_succ_le h) d]

theorem parallel (g : Nested x) (e : i < x.width) (h : o ≤ x.count)
    (l : a < o) (z : touches x a i = true) (d : Fast.depth x i o = Fast.depth x i (a+1)) :
    Fast.depth x (peak x a) o = Fast.depth x (peak x a) (a+1) := by
  have r := g.has a (l.trans_le h)
  induction o,l using Nat.le_induction with
  | base => rfl
  | succ o l ih =>
    have y : touches x o i ≠ true := by
      intro w
      rw [depth_add w] at d
      have := depth_mono x i (show a+1 ≤ o from l)
      omega
    have u : touches x o (peak x a) ≠ true :=
      fun w => y (g.up a o (Nat.le_of_succ_le l) h _ r.1 r.2 w i e z)
    rw [depth_skip u]
    exact ih (Nat.le_of_succ_le h) ((depth_skip y).symm.trans d)

theorem Models.later {t : Token} {w : Slot} (q : Models x a j t w)
    (g : Nested x) (e : j < x.width) (l : a ≤ o) (h : o ≤ x.count) :
    Models x o j t w := by
  induction o,l using Nat.le_induction with
  | base => exact q
  | succ o l ih => exact (ih (Nat.le_of_succ_le h)).keep g h e

theorem Models.intact {t : Token} (q : Models x a j t (act x p tip a j))
    (g : Nested x) (e : j < x.width) (l : a ≤ o) (h : o ≤ x.count)
    (d : Fast.depth x j o = Fast.depth x j a) :
    Models x o j t (act x p tip o j) := by
  rw [act_same p tip e l d]
  exact q.later g e l h

/-! Store one token per event. For a nonpivot, reconstruct its installation on demand using the previous pivot token. -/
section

abbrev Counts := Mem Ids × Mem Ids
abbrev Stats := Mem Counts × Mem Bool
abbrev Plan (F : Type) := (Cache F × Stats) × Mem ℕ × Mem ℕ
abbrev Log := Mem Token

namespace Plan
variable (y : Plan F)
abbrev fast := y.1.1
abbrev file := y.fast.1.1.1
abbrev stats := y.1.2
abbrev tags := y.2.1
abbrev tips := y.2.2

def initial (i : ℕ) :=
  let k := y.tags i-1
  Token.first (false,k,y.tips k)

def before (o i : ℕ) := ((y.stats.1 o).1 i).1
def after (o i : ℕ) := ((y.stats.1 o).2 i).1
def mix (o i : ℕ) := decide (i = peak y.file o) && y.stats.2 o
def same (o i : ℕ) := decide (y.before o i = y.after o i)
def old (o i : ℕ) := (prefixAt y.fast i o).1.1
def source (l : Log) (o i : ℕ) :=
  if Fast.height y.fast i o = 0 then y.initial (y.file.root i)
  else l (recent y.fast i o)
def update (l : Log) (o i : ℕ) :=
  actToken (y.source l o i) (y.old o i) i o (loc y.file o i) (y.same o i) (y.mix o i)
def write (o : ℕ) (l : Log) := store l o (y.update l o (peak y.file o))
def log := scan (fun _ => Token.first vacantPointer) y.write
def latest (l : Log) (o i : ℕ) :=
  if Fast.height y.fast i o = 0 then y.initial i
  else y.update l (recent y.fast i o) i
end Plan

def plan (x : Refill.File F) (v : Ranges) (p : ℕ) (tip : Mem ℕ) (s : Stats) : Plan F :=
  ((cache x v,s),baseTags p x.root tip,tip)

structure Ready (x : Refill.File F) (v : Ranges) (s : Stats) : Prop where
  good : Good x v
  nested : Nested x
  root : Roots x
  counts : ∀ o < x.count,
    s.1 o = (preimages (point x o) x.rows,preimages (center x o) x.rows)
  row : x.rows ≤ x.width
  mix : ∀ o < x.count, s.2 o = true ↔ clash x o

def Logged (x : Refill.File F) (p : ℕ) (tip : Mem ℕ) (l : Log) (n : ℕ) :=
  ∀ o < n, Models x (o+1) (peak x o) (l o) (act x p tip (o+1) (peak x o))

end

/-! Identify the counters used by the compact update with the old full-width survey. -/
section

theorem pre_congr {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : preimages f n = preimages g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (preimages f n) (f n) (pushId n (preimages f n (f n))) =
      store (preimages g n) (g n) (pushId n (preimages g n (g n)))
    rw [h n (Nat.lt_succ_self _),ih (fun i e => h i (Nat.lt_succ_of_lt e))]

variable {s : Stats} {l : Log}
namespace Ready
variable (q : Ready x v s)
local notation "Y" => (plan x v p tip s)
include q

theorem pre (p : ℕ) (tip : Mem ℕ) (h : o < x.count) :
    (s.1 o).1 = (event x p tip o).bind.1.2.1 ∧
    (s.1 o).2 = (event x p tip o).bind.1.2.2.1 := by
  rw [q.counts o h]
  exact ⟨(pre_congr (n:=x.rows) (fun i t => old_eq p tip o (t.trans_le q.row))).symm,
    (pre_congr (n:=x.rows) (fun i t => now_eq p tip o (t.trans_le q.row))).symm⟩

theorem eq_same (p : ℕ) (tip : Mem ℕ) (h : o < x.count) (j : ℕ) :
    (plan x v p tip s).same o j = balanced x p tip o j := by
  change decide (((s.1 o).1 j).1 = ((s.1 o).2 j).1) = _
  rw [(q.pre p tip h).1,(q.pre p tip h).2];rfl

theorem eq_mix (p : ℕ) (tip : Mem ℕ) (h : o < x.count) (e : j < x.width) :
    (plan x v p tip s).mix o j = (event x p tip o).bind.1.mixed j := by
  change (decide (j = peak x o) && s.2 o) = _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_iff,q.mix o h,check_clash p tip q.nested h e]

theorem eq_old (p : ℕ) (tip : Mem ℕ) (h : o ≤ x.count) (e : i < x.width) :
    (plan x v p tip s).old o i = headAt x o i :=
  congrArg (fun z : Info F => z.1.1) (q.good.prefix_value e h)

end Ready

end

/-! Bucket together only axes entering a run. All older members already share its pivot. -/
def differs (q : Cache F) (k o i : ℕ) :=
  !decide ((partialAt q i o k).1.1 = (partialAt q (peak q.1.1.1 o) o k).1.1)

def conflict (q : Cache F) (k : ℕ) :=
  bucket (q.1.1.2.2.1 k) (fun i => differs q k (q.1.1.2.2.1 k i) i) q.1.1.1.width

def conflicts (q : Cache F) := tab (fun _ => 0) q.1.1.2.1.1 (conflict q)

def hasMix (q : Cache F) (d : Grid ℕ) (o : ℕ) :=
  !decide (d (Fast.zone q.1.1.2.1 o) o = 0)
def bits (q : Cache F) := tab false q.1.1.1.count (hasMix q (conflicts q))

theorem prior (g : Good x v) (m : Nested x) (b : k < v.1.1) (u : o < cut v.1 (k+1))
    (e : i < x.width) (l : v.2.1 k i < o) :
    headAt x o i = headAt x o (peak x o) := by
  have t := (g.inside k b i e).1.trans_lt l
  have h := u.trans_le (g.partition.upper b)
  have w : cut v.1 k ≤ o-1 := by omega
  have r : o-1 < cut v.1 (k+1) := by omega
  have y := (g.live k b (o-1) w r i e).2 (by omega)
  have p : peak x o = peak x (o-1) :=
    (g.partition.same k b o t.le u).trans (g.partition.same k b _ w r).symm
  have z := (m.has (o-1) (r.trans_le (g.partition.upper b))).2
  rw [p]
  exact (show headAt x o i = peak x (o-1) by
    simpa only [Nat.sub_add_cancel (show 1 ≤ o by omega)] using head_add y).trans
    (show headAt x o (peak x (o-1)) = peak x (o-1) by
      simpa only [Nat.sub_add_cancel (show 1 ≤ o by omega)] using head_add z).symm

theorem differs_at (g : Good x v) (m : Nested x) (h : o < x.count) (e : i < x.width) :
    differs (cache x v) (Fast.zone v.1 o) o i = true ↔ headAt x o i ≠ headAt x o (peak x o) := by
  change (!decide ((prefixAt (cache x v) i o).1.1 =
    (prefixAt (cache x v) (peak x o) o).1.1)) = true ↔ _
  rw [Bool.not_eq_true',decide_eq_false_iff_not,g.prefix_value e h.le,
    g.prefix_value (m.has _ h).1 h.le]
  rfl

theorem clash_bits (g : Good x v) (m : Nested x) (h : o < x.count) :
    bits (cache x v) o = true ↔ clash x o := by
  let k := Fast.zone v.1 o
  obtain ⟨b,l,u⟩ := g.zone_valid h
  change tab false x.count (hasMix (cache x v) (conflicts (cache x v))) o = true ↔ _
  rw [tab_in _ _ h]
  change (!decide (tab (fun _ => 0) v.1.1 (conflict (cache x v)) k o = 0)) = true ↔ _
  rw [tab_in _ _ b,Bool.not_eq_true',decide_eq_false_iff_not]
  change bucket (v.2.1 k) (fun i => differs (cache x v) k (v.2.1 k i) i) x.width o ≠ 0 ↔ _
  rw [bucket_iff]
  constructor
  · rintro ⟨i,e,w,r⟩
    rw [r] at w
    exact ⟨i,e,(g.live k b o l u i e).2 r.le,(differs_at g m h e).mp w⟩
  rintro ⟨i,e,a,t⟩
  have r := ((g.live k b o l u i e).1 a).eq_of_not_lt (fun w => t (prior g m b u e w))
  exact ⟨i,e,by rw [r];exact (differs_at g m h e).mpr t,r⟩

/-! Induction over the sparse log and reconstruction of every current per-axis slot. -/
section

theorem Logged.mono {l : Log} (r : Logged x p tip l b) (h : a ≤ b) :
    Logged x p tip l a := fun o e => r o (e.trans_le h)

variable {s : Stats} {l : Log}
namespace Ready
variable (q : Ready x v s)
include q

theorem seed (p : ℕ) (tip : Mem ℕ) (e : i < x.width) (z : Fast.depth x i o = 0) :
    Models x o i ((plan x v p tip s).initial i) (act x p tip o i) := by
  rw [act_start p tip e z]
  exact Models.first _ _ _ _

theorem source (r : Logged x p tip l o) (h : o ≤ x.count) (e : i < x.width) :
    Models x o (headAt x o i) ((plan x v p tip s).source l o i) (act x p tip o (headAt x o i)) := by
  change Models x o (headAt x o i) (if Fast.height (cache x v) i o = 0 then
    (plan x v p tip s).initial (x.root i) else l (recent (cache x v) i o)) _
  rw [q.good.height_eq e h]
  rcases (Fast.depth x i o).eq_zero_or_pos with z|z
  · rw [ite_eq_left z,head_start z]
    exact q.seed p tip (q.root.bound i e) (untouched q.root e h z)
  obtain ⟨a,b,u,c⟩ := q.good.most_recent e h z
  rw [ite_eq_right z.ne',c]
  exact (r _ a).intact q.nested (q.nested.has _ (a.trans_le h)).1 a h
    (parallel q.nested e h a b u.symm)

theorem updated (r : Logged x p tip l o) (h : o < x.count) (e : i < x.width)
    (a : touches x o i = true) :
    Models x (o+1) i ((plan x v p tip s).update l o i) (act x p tip (o+1) i) := by
  rw [Plan.update,q.eq_same p tip h,q.eq_mix p tip h e,q.eq_old p tip h.le e]
  exact changed q.nested h e a (q.source r h.le e)

theorem logged (p : ℕ) (tip : Mem ℕ) (h : o ≤ x.count) :
    Logged x p tip ((plan x v p tip s).log o) o := by
  induction o with
  | zero => intro _ t;omega
  | succ o ih =>
    have u := ih (Nat.le_of_succ_le h)
    have g := q.nested.has o h
    intro b r
    change Models x (b+1) (peak x b)
      (store ((plan x v p tip s).log o) o ((plan x v p tip s).update ((plan x v p tip s).log o) o (peak x o)) b) _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with f|f
    · subst b
      rw [store_same];exact q.updated u h g.1 g.2
    rw [store_other _ _ f.ne];exact u b f

theorem current (r : Logged x p tip l o) (h : o ≤ x.count) (e : i < x.width) :
    Models x o i ((plan x v p tip s).latest l o i) (act x p tip o i) := by
  change Models x o i (if Fast.height (cache x v) i o = 0 then
    (plan x v p tip s).initial i else (plan x v p tip s).update l (recent (cache x v) i o) i) _
  rw [q.good.height_eq e h]
  rcases (Fast.depth x i o).eq_zero_or_pos with z|z
  · rw [ite_eq_left z]
    exact q.seed p tip e z
  obtain ⟨a,b,u,_⟩ := q.good.most_recent e h z
  rw [ite_eq_right z.ne']
  exact (q.updated (r.mono a.le) (a.trans_le h) e b).intact q.nested e a h u.symm

theorem lookup (p : ℕ) (tip : Mem ℕ) (h : o ≤ x.count) (e : i < x.width) :
    expand (cache x v) i ((plan x v p tip s).latest ((plan x v p tip s).log x.count) o i) =
      act x p tip o i :=
  (q.current ((q.logged p tip le_rfl).mono h) h e).expanded q.good h

end Ready

end

/-! The old and new row buckets and the per-event merge bit suffice for the sparse log. -/
def lens (q : Cache F) (o k i : ℕ) :=
  if touches q.1.1.1 o i then (partialAt q i o k).1.1 else q.1.1.1.root i
def countAt (q : Cache F) (o k : ℕ) : Counts :=
  (preimages (lens q o k) q.1.1.1.rows,preimages (center q.1.1.1 o) q.1.1.1.rows)
def numbers (q : Cache F) (o : ℕ) := countAt q o (Fast.zone q.1.1.2.1 o)
def blankCounts : Counts := ((fun _ => (0,fun _ => 0)),fun _ => (0,fun _ => 0))
def reports (q : Cache F) : Stats :=
  (tab blankCounts q.1.1.1.count (numbers q),bits q)

theorem available (g : Good x v) (m : Nested x) (r : Roots x) (e : x.rows ≤ x.width) :
    Ready x v (reports (cache x v)) := by
  refine ⟨g,m,r,?_,e,fun o h => clash_bits g m h⟩
  intro o h
  change tab blankCounts x.count (numbers (cache x v)) o = _
  rw [tab_in _ _ h]
  refine Prod.ext (pre_congr ?_) rfl
  intro i a
  change (if touches x o i then (prefixAt (cache x v) i o).1.1 else x.root i) = _
  rw [g.prefix_value (a.trans_le e) h.le];rfl

def compact (q : Cache F) (p : ℕ) (tip : Mem ℕ) : Plan F :=
  ((q,reports q),baseTags p q.1.1.1.root tip,tip)
def history (y : Plan F) := y.log y.file.count
def openAt (y : Plan F) (l : Log) (o i : ℕ) := expand y.fast i (y.latest l o i)

theorem recover (g : Good x v) (m : Nested x) (r : Roots x) (e : x.rows ≤ x.width)
    (p : ℕ) (tip : Mem ℕ) (h : o ≤ x.count) (b : i < x.width) :
    let y := compact (cache x v) p tip
    openAt y (history y) o i = act x p tip o i :=
  (available g m r e).lookup p tip h b

/-! Elementary programs for binary search predicates, boundary evaluation and row bucket keys. -/
section
variable {X : Type} {q : X → Cache F} {y : X → Refill.File F} {i₀ k₀ o₀ j₀ : X → ℕ}

theorem fix_size (e : Fixed F y) : Fixed F (fun z => (y z).width) := e.seq fixed_width
theorem fix_records (e : Fixed F y) : Fixed F (fun z => (y z).count) := e.fst.fst.snd.snd.fst

theorem fix_touches (e : Fixed F y) (a : Fixed F o₀) (b : Fixed F i₀) :
    Fixed F (fun z => touches (y z) (o₀ z) (i₀ z)) :=
  (e.fst.fst.snd.snd.snd.fst.snd.get a).snd.snd.snd.snd.get b

theorem fix_loc (e : Fixed F y) (a : Fixed F o₀) (b : Fixed F i₀) :
    Fixed F (fun z => loc (y z) (o₀ z) (i₀ z)) :=
  ((Fixed.num 1).inc (a.times ((Fixed.num 2).times (fix_size e)))).inc ((Fixed.num 2).times b)

theorem fix_partial (g : Fixed F q) (i : Fixed F i₀) (o : Fixed F o₀) (k : Fixed F k₀) :
    Fixed F (fun z => partialAt (q z) (i₀ z) (o₀ z) (k₀ z)) := by
  have r := (g.snd.get k).get i
  exact (k.lt g.fst.fst.snd.fst.fst).by_test
    (fixed_block g.fst.fst.fst g.fst.fst.snd g.fst.snd k i o r) r

theorem fix_differs (g : Fixed F q) (k : Fixed F k₀) (o : Fixed F o₀) (i : Fixed F i₀) :
    Fixed F (fun z => differs (q z) (k₀ z) (o₀ z) (i₀ z)) :=
  ((fix_partial g i o k).fst.fst.eq (fix_partial g (fixed_peak g.fst.fst.fst o) o k).fst.fst).neg

theorem fix_lens (g : Fixed F q) (o : Fixed F o₀) (k : Fixed F k₀) (i : Fixed F i₀) :
    Fixed F (fun z => lens (q z) (o₀ z) (k₀ z) (i₀ z)) :=
  (fix_touches g.fst.fst.fst o i).branch (fix_partial g i o k).fst.fst (g.fst.fst.fst.snd.get i)

theorem fix_center (e : Fixed F y) (a : Fixed F o₀) (b : Fixed F i₀) :
    Fixed F (fun z => center (y z) (o₀ z) (i₀ z)) :=
  (fix_touches e a b).branch (fixed_peak e a) b

theorem pay_zone (a : ι → Cache F × ℕ) :
    Paid F a (fun i => Fast.zone (a i).1.1.1.2.1 (a i).2) (fun i => Fast.price (a i).1) := by
  have y := Fixed.var (F:=F) (X:=(Cache F × ℕ) × ℕ)
  have t := y.fst.fst.fst.fst.snd.fst
  have r := (y.snd.lt t.fst).branch
    (y.fst.snd.lt (t.snd.get (y.snd.inc (.num 1))).snd) (.bit true)
  have z := Fixed.var (F:=F) (X:=Cache F × ℕ)
  have k := Bisect.paid (a:=a) (f:=fun i => past (a i).1.1.1.2.1 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) z.fst.fst.fst.snd.fst.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  exact k

end

end NR53.Branched.Restitch.Slim
