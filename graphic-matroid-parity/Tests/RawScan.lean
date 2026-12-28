import GMP.Screen.Exact
import GMP.Reduction.Array.Build
import GMP.Solver.Input
import GMP.Simplified.Rate

/-!
# Long walks before duplicate removal

Let s = 2^h. Take two disjoint copies of the same tree on s vertices
and one isolated vertex. Each pair contains the same edge in both
copies. Recursively process the two halves of each nonsingleton
interval before joining their last vertices, left endpoint first.
Then offer r further copies of the first pair. Reverse the list
for the decreasing greedy scan.

The test below uses the actual parent arrays. The first s-1 trials
traverse no strict links. Each remaining trial is rejected after
walking h, h-1, h and h-1 links. Thus for r = s^2 the initial test
takes order s^2 h. Even the full simplify-first price is O(s^2).

`certificate` gives the exact scan charge, optimality of its mask
and failure of its stopping test. `separation` works for every
continuation in `Screen.compile` and every proposed constant for
`Simplified.price`. It concerns this particular initial test.
-/

namespace GMP.RawScan

open Cost Reduction.ArrayCode

/-- One edge in each copy. -/
def both (s x y : ℕ) : Pair := ((x,y),(s+x,s+y))

/-- Final vertex of the block of size 2^h starting at a. -/
def last (a h : ℕ) := a + 2^h - 1

def tree (s a : ℕ) : ℕ → List Pair
  | 0 => []
  | h+1 => tree s a h ++ tree s (a+2^h) h ++ [both s (last a h) (last a (h+1))]

def trials (s h r : ℕ) := tree s 0 h ++ List.replicate r (both s 0 1)

theorem tree_length (s a h : ℕ) : (tree s a h).length + 1 = 2^h := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    simp only [tree,List.length_append,List.length_cons,List.length_nil,pow_succ]
    have l := ih a
    have r := ih (a+2^h)
    omega

/-- Parent arrays, number accepted and total depth, all after a prefix. -/
abbrev Stats := Cells × ℕ × ℕ

def visit (u : Stats) (p : Pair) : Stats :=
  let t := (Greedy.plan u.1.2 (Greedy.locate u.1.1 p).1).1
  let take := (Greedy.passes t).1
  (if take then (Greedy.commit u.1 t).1 else u.1,
   u.2.1 + if take then 1 else 0,
   u.2.2 + Screen.pairDepth u.1.1 u.1.1.size p)

def beginAt (n : ℕ) : Stats := ((Greedy.start n).1,0,0)

def row (d : Cells) (s i : ℕ) :=
  (load d.1 i, load d.1 (s+i), load d.2 i, load d.2 (s+i))

def entry (s r w : ℕ) := (r, s+r, w, w)

def Size (d : Cells) (s : ℕ) := d.1.size = 2*s+1 ∧ d.2.size = 2*s+1

private theorem start_eq (s : ℕ) :
    let d := (beginAt (2*s+1)).1
    Size d s ∧ ∀ i < s, row d s i = entry s i 1 := by
  let d := (beginAt (2*s+1)).1
  have ok : Greedy.Valid (id : Greedy.Color (2*s+1)) d := (Greedy.start_spec _).1
  have lookup (j : ℕ) (hj : j < 2*s+1) : load d.1 j = j ∧ load d.2 j = 1 := by
    let v : Fin (2*s+1) := ⟨j,hj⟩
    have h := ok.root v rfl
    rw [Greedy.component_id,Finset.card_singleton] at h
    exact h
  refine ⟨⟨ok.space,ok.width⟩,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := lookup i (by omega)
  obtain ⟨c,e⟩ := lookup (s+i) (by omega)
  change row d s i = _
  rw [row,a,b,c,e]
  rfl

private theorem fresh_root {a : Array ℕ} {v : ℕ} (h : load a v = v) :
    (Greedy.root a v).1 = v ∧ Screen.depth a a.size v = 0 := by
  simp only [Greedy.root,Cost.bind,size,repeatUntil]
  cases a.size <;> simp [untilFrom,Greedy.seek_eq,Screen.depth,h]

private theorem prefer {a : Array ℕ} {i j : ℕ} (le : load a i ≤ load a j) :
    (Greedy.choose a (i,j)).1 = (i,j) := by
  have rd (x : ℕ) : Cost.read a x 0 = (load a x,1) := rfl
  simp only [Greedy.choose,Cost.bind,rd,branch,Cost.le,le,decide_true,ite_true,ret]

private theorem plan_first {a : Array ℕ} {s i j : ℕ} (le : load a i ≤ load a j)
    (small : i < s) :
    (Greedy.plan a (both s i j)).1 = both s i j := by
  have t := prefer le
  have u (x : ℕ) : (Greedy.project (i,j) (s+x)).1 = s+x := by
    simp [Greedy.project,branch,Cost.eq,ret,show s+x ≠ i by omega]
  simp only [both,Greedy.plan,Cost.bind,t,u,ret]

private theorem attach_value (d : Cells) (i j : ℕ) :
    (Greedy.attach d i j).1 =
      (d.1.setIfInBounds i j,d.2.setIfInBounds j (load d.2 i + load d.2 j)) := rfl

private theorem single (d : Cells) (i j : ℕ) (small : i < d.1.size) (large : j < d.2.size) :
    let e := (Greedy.attach d i j).1
    e.1.size = d.1.size ∧ e.2.size = d.2.size ∧
    (∀ x, load e.1 x = if i = x then j else load d.1 x) ∧
    (∀ x, load e.2 x = if j = x then load d.2 i + load d.2 j else load d.2 x) := by
  simp only [attach_value,Array.size_setIfInBounds,load_write _ _ _ _ small,
    load_write _ _ _ _ large,implies_true,true_and]

variable {s a h i j w : ℕ} {u : Stats}

private theorem room {x s : ℕ} (h : x < s) :
    x < 2*s+1 ∧ s+x < 2*s+1 := by omega

private theorem apart {x s : ℕ} (h : x < s) (y : ℕ) : x ≠ s+y := by omega

private theorem join (sz : Size u.1 s) (ij : i < j) (js : j < s)
    (l : row u.1 s i = entry s i w) (r : row u.1 s j = entry s j w) :
    let v := visit u (both s i j)
    Size v.1 s ∧ v.2.1 = u.2.1+1 ∧ v.2.2 = u.2.2 ∧
    row v.1 s i = entry s j w ∧ row v.1 s j = entry s j (w+w) ∧
    ∀ x < s, x ≠ i → x ≠ j → row v.1 s x = row u.1 s x := by
  obtain ⟨sa,sb⟩ := sz
  simp only [row,entry,Prod.mk.injEq] at l r
  obtain ⟨l1,l2,l3,l4⟩ := l
  obtain ⟨r1,r2,r3,r4⟩ := r
  obtain ⟨li,di⟩ := fresh_root l1
  obtain ⟨lj,dj⟩ := fresh_root r1
  obtain ⟨ri,ei⟩ := fresh_root l2
  obtain ⟨rj,ej⟩ := fresh_root r2
  have loc : (Greedy.locate u.1.1 (both s i j)).1 = both s i j := by
    simp only [Greedy.locate,Greedy.side,Cost.bind,ret,both,li,lj,ri,rj]
  have dep : Screen.pairDepth u.1.1 u.1.1.size (both s i j) = 0 := by
    simp [Screen.pairDepth,both,di,dj,ei,ej]
  have plan := plan_first (a := u.1.2) (i := i) (j := j) (s := s)
    (by rw [l3,r3]) (ij.trans js)
  have pass : (Greedy.passes (both s i j)).1 = true := by
    simp [Greedy.passes,Greedy.different,both,Cost.bind,Cost.eq,Cost.neg,Cost.conj,
      Nat.ne_of_lt ij]
  let d := (Greedy.attach u.1 i j).1
  obtain ⟨da,db,pa,wa⟩ := single u.1 i j
    (by rw [sa]; exact (room (ij.trans js)).1) (by rw [sb]; exact (room js).1)
  have ti : load d.2 (s+i) = w := by rw [wa,ite_eq_right (apart js i),l4]
  have tj : load d.2 (s+j) = w := by rw [wa,ite_eq_right (apart js j),r4]
  have snd := prefer (ti.trans tj.symm).le
  let e := (Greedy.attach d (s+i) (s+j)).1
  have co : (Greedy.commit u.1 (both s i j)).1 = e := by
    simp only [Greedy.commit,Greedy.joinSecond,Cost.bind,both]
    rw [snd]
  obtain ⟨ea,eb,pb,wb⟩ := single d (s+i) (s+j)
    (by unfold d; rw [da,sa]; exact (room (ij.trans js)).2) (by unfold d; rw [db,sb]; exact (room js).2)
  have atRow (x : ℕ) (hx : x < s) :
      row e s x =
        (if i = x then j else load u.1.1 x,
         if i = x then s+j else load u.1.1 (s+x),
         if j = x then w+w else load u.1.2 x,
         if j = x then w+w else load u.1.2 (s+x)) := by
    have ai : s+i ≠ x := (apart hx i).symm
    have aj : s+j ≠ x := (apart hx j).symm
    have bi : i ≠ s+x := apart (ij.trans js) x
    have bj : j ≠ s+x := apart js x
    simp only [row,e,pb,wb,ti,tj]
    simp [d,pa,wa,l3,r3,ai,aj,bi,bj]
  simp only [visit,loc,plan,pass,ite_true,co,dep,Nat.add_zero]
  refine ⟨⟨ea.trans (da.trans sa),eb.trans (db.trans sb)⟩,trivial,trivial,?_,?_,?_⟩
  · rw [atRow _ (ij.trans js)]
    simp [entry,ij.ne',l3,l4]
  · rw [atRow _ js]
    simp [entry,ij.ne,r1,r2]
  intro x hx ex ey
  rw [atRow _ hx]
  simp [row,ex.symm,ey.symm]

private theorem last_lt (a h : ℕ) : last a h < last a (h+1) := by
  have : 0 < 2^h := by positivity
  unfold last
  rw [pow_succ]
  omega

private theorem last_le {i h : ℕ} (a : ℕ) (ih : i ≤ h) : last a i ≤ last a h :=
  Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2) ih) a) _

/-- The first two leaves climb a single chain through the successive
rightmost vertices of the leftmost blocks. The other copy is identical. -/
structure Built (s a h : ℕ) (u v : Stats) : Prop where
  size : Size v.1 s
  count : v.2.1 + 1 = u.2.1 + 2^h
  depth : v.2.2 = u.2.2
  off : ∀ x < s, x < a ∨ a+2^h ≤ x → row v.1 s x = row u.1 s x
  top : row v.1 s (last a h) = entry s (last a h) (2^h)
  link : ∀ i < h, row v.1 s (last a i) = entry s (last a (i+1)) (2^i)

theorem build (sz : Size u.1 s) (fits : a+2^h ≤ s)
    (init : ∀ x, a ≤ x → x < a+2^h → row u.1 s x = entry s x 1) :
    Built s a h u ((tree s a h).foldl visit u) := by
  induction h generalizing a u with
  | zero =>
    simp only [tree,List.foldl_nil]
    refine ⟨sz,rfl,rfl,fun _ _ _ => rfl,?_,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    simpa [last] using init a le_rfl (by simp)
  | succ h ih =>
    have p : 0 < 2^h := by positivity
    rw [pow_succ] at fits init
    let v := (tree s a h).foldl visit u
    have l : Built s a h u v := ih sz (by omega) fun x he lt => init x he (by omega)
    let w := (tree s (a+2^h) h).foldl visit v
    have r : Built s (a+2^h) h v w := by
      apply ih l.size (by omega)
      intro x he lt
      rw [l.off x (by omega) (.inr he)]
      exact init x (by omega) (by omega)
    have j := last_lt a h
    have fits' : last a (h+1) < s := by unfold last; rw [pow_succ]; omega
    have right : last (a+2^h) h = last a (h+1) := by
      unfold last
      rw [pow_succ]
      omega
    have ll := l.top
    rw [← r.off (last a h) (by omega) (.inl (by unfold last; omega))] at ll
    have rr := r.top
    rw [right] at rr
    obtain ⟨sz',q,d,left,top,off⟩ := join r.size j fits' ll rr
    simp only [tree,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨sz',?_,d.trans (r.depth.trans l.depth),?_,?_,?_⟩
    · rw [q,pow_succ]
      have lq := l.count
      have rq := r.count
      omega
    · intro x hx elsewhere
      rw [pow_succ] at elsewhere
      rw [off x hx (by unfold last; omega) (by unfold last; rw [pow_succ]; omega),
        r.off x hx (by omega),l.off x hx (by omega)]
    · rw [top,show 2^(h+1) = 2^h+2^h by rw [pow_succ]; omega]
    intro i hi
    by_cases eq : i = h
    · subst i
      exact left
    have less := (last_lt a i).trans_le (last_le a (by omega : i+1 ≤ h))
    rw [off (last a i) (by omega) (by omega) (by omega),r.off _ (by omega)
      (.inl (by unfold last at *; omega))]
    exact l.link i (by omega)

/-- Walk a chain at vertices a+2^i-1 with enough fuel for the root. -/
private theorem trace_chain (p : Array ℕ) (a h : ℕ)
    (top : load p (last a h) = last a h)
    (links : ∀ i < h, load p (last a i) = last a (i+1)) (i f j : ℕ)
    (hi : i ≤ h) (large : h-i < f) :
    (untilFrom (Greedy.seek p) f j (last a i)).1 = last a h ∧
    Screen.depth p f (last a i) = h-i := by
  induction f generalizing i j with
  | zero => omega
  | succ f ih =>
    rw [untilFrom,Greedy.seek_eq,Screen.depth]
    by_cases eq : i = h
    · subst i
      simp [top]
    have lt : i < h := by omega
    have ne := (last_lt a i).ne'
    obtain ⟨value,price⟩ := ih (i+1) (j+1) lt (by omega)
    simp only [links i lt,ne,decide_false,Bool.false_eq_true,ite_false,value,price]
    exact ⟨trivial,by omega⟩

private theorem trace_ends (p : Array ℕ) (a h : ℕ)
    (top : load p (last a h) = last a h)
    (links : ∀ i < h, load p (last a i) = last a (i+1))
    (hh : 0 < h) (f : h < p.size) :
    (Greedy.root p a).1 = last a h ∧ (Greedy.root p (a+1)).1 = last a h ∧
    Screen.depth p p.size a = h ∧ Screen.depth p p.size (a+1) = h-1 := by
  obtain ⟨u,d⟩ := trace_chain p a h top links 0 p.size 0 (by omega) (by omega)
  obtain ⟨v,e⟩ := trace_chain p a h top links 1 p.size 0 hh (by omega)
  rw [show last a 0 = a by simp [last]] at u d
  rw [show last a 1 = a+1 by simp [last]] at v e
  exact ⟨u,v,d,e⟩

variable {v : Stats}

private theorem rejects (state : Built s 0 h u v) (width : s = 2^h) (pos : 0 < h) :
    visit v (both s 0 1) = (v.1,v.2.1,v.2.2 + (4*h-2)) := by
  have top := state.top
  have links := state.link
  simp only [row,entry,Prod.mk.injEq] at top links
  have f : h < v.1.1.size := by
    rw [state.size.1,width]
    have := Nat.lt_two_pow_self (n:=h)
    omega
  obtain ⟨t1,t2,d1,d2⟩ := trace_ends v.1.1 0 h top.1 (fun i hi => (links i hi).1) pos f
  have atS (i : ℕ) : last s i = s + last 0 i := by
    have : 0 < 2^i := by positivity
    unfold last
    omega
  obtain ⟨t3,t4,d3,d4⟩ := trace_ends v.1.1 s h (by rw [atS]; exact top.2.1)
    (fun i hi => by rw [atS,atS]; exact (links i hi).2.1) pos f
  let x := last 0 h
  have loc : (Greedy.locate v.1.1 (both s 0 1)).1 = both s x x := by
    simp only [Greedy.locate,Greedy.side,Cost.bind,ret,both,Nat.add_zero,t1,t2,t3,t4,atS,x]
  have plan := plan_first (a := v.1.2) (i := x) (j := x) (s := s)
    le_rfl (by
      have : 0 < 2^h := by positivity
      unfold x last
      omega)
  have miss : (Greedy.passes (both s x x)).1 = false := by
    simp [Greedy.passes,Greedy.different,both,Cost.bind,Cost.eq,Cost.neg,Cost.conj]
  have dep : Screen.pairDepth v.1.1 v.1.1.size (both s 0 1) = 4*h-2 := by
    simp only [Screen.pairDepth,both,Nat.add_zero,d1,d2,d3,d4]
    omega
  simp [visit,loc,plan,miss,dep]

theorem balanced (h r : ℕ) (hh : 0 < h) :
    let s := 2^h
    let report := (trials s h r).foldl visit (beginAt (2*s+1))
    report.2.1 = s-1 ∧ report.2.2 = r*(4*h-2) := by
  let s := 2^h
  let u := beginAt (2*s+1)
  let v := (tree s 0 h).foldl visit u
  obtain ⟨sz,blank⟩ := start_eq s
  have state : Built s 0 h u v := build sz (by simp [s]) (fun i _ hi => blank i (by omega))
  have once := rejects state rfl hh
  have rep (k : ℕ) : (List.replicate k (both s 0 1)).foldl visit v =
      (v.1,v.2.1,v.2.2+k*(4*h-2)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ',List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
      have add : ∀ t, visit (v.1,v.2.1,t) (both s 0 1) =
          ( (visit v (both s 0 1)).1, (visit v (both s 0 1)).2.1,
            t + Screen.pairDepth v.1.1 v.1.1.size (both s 0 1)) := fun _ => rfl
      have d : Screen.pairDepth v.1.1 v.1.1.size (both s 0 1) = 4*h-2 :=
        Nat.add_left_cancel (congrArg (fun z : Stats => z.2.2) once)
      rw [add,once,d,Nat.succ_mul k (4*h-2),Nat.add_assoc]
  simp only [trials,List.foldl_append]
  rw [rep,state.depth]
  have cnt := state.count
  change v.2.1+1 = 0+s at cnt
  change v.2.1 = s-1 ∧ 0+r*(4*h-2) = r*(4*h-2)
  exact ⟨by omega,Nat.zero_add _⟩

/-! ## Encode the list in the order required by the solver -/

private def vertex (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩

private def segment (n : ℕ) (e : Edge) :=
  (vertex n e.1,vertex n e.2)

def label (L : List Pair) (p : Fin L.length) : Pair :=
  L[L.length-(p.val+1)]'(by have := p.isLt; omega)

def graph (n : ℕ) (L : List Pair) : Instance (Fin (n+1)) (Fin L.length) :=
  ⟨fun z => segment n (if z.2 then (label L z.1).2 else (label L z.1).1)⟩

def Fits (n : ℕ) (L : List Pair) : Prop :=
  ∀ p ∈ L, p.1.1 ≤ n ∧ p.1.2 ≤ n ∧ p.2.1 ≤ n ∧ p.2.2 ≤ n

private theorem restored {n : ℕ} {L : List Pair} (fit : Fits n L) (hi : i < L.length) :
    raw (graph n L) ⟨L.length-(i+1),by omega⟩ = L[i] := by
  have e : label L ⟨L.length-(i+1),by omega⟩ = L[i] := by
    have t : L.length-(L.length-(i+1)+1) = i := by omega
    unfold label
    simp only [t]
  obtain ⟨a,b,c,d⟩ := fit _ (List.getElem_mem hi)
  simp only [raw,graph,e,pairIndex,edgeIndex,Bool.false_eq_true,ite_false,ite_true,segment,vertex,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le a),Nat.mod_eq_of_lt (Nat.lt_succ_of_le b),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le c),Nat.mod_eq_of_lt (Nat.lt_succ_of_le d)]

private theorem inside {e : Pair} (he : e ∈ tree s a h) :
    ∃ i j, e = both s i j ∧ a ≤ i ∧ i < j ∧ j < a+2^h := by
  induction h generalizing a with
  | zero => simp [tree] at he
  | succ h ih =>
    simp only [tree,List.mem_append,List.mem_singleton] at he
    rw [pow_succ]
    rcases he with (left | right) | rfl
    · obtain ⟨x,y,u,l,t,b⟩ := ih left
      exact ⟨x,y,u,l,t,by omega⟩
    · obtain ⟨x,y,u,l,t,b⟩ := ih right
      exact ⟨x,y,u,by omega,t,by omega⟩
    have : 0 < 2^h := by positivity
    exact ⟨_,_,rfl,by unfold last; omega,last_lt a h,by unfold last; rw [pow_succ]; omega⟩

private theorem in_range (r : ℕ) (hh : 0 < h) :
    Fits (2*2^h) (trials (2^h) h r) := by
  intro p hp
  rcases List.mem_append.mp hp with member | copy
  · obtain ⟨x,y,rfl,lo,xy,hi⟩ := inside member
    unfold both
    dsimp only
    omega
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp copy
  have := Nat.lt_two_pow_self (n:=h)
  unfold both
  dsimp only
  omega

private theorem included (s : ℕ) (hh : 0 < h) : both s 0 1 ∈ tree s 0 h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [tree]
    cases h with
    | zero => simp [tree,last]
    | succ i =>
      exact List.mem_append_left _ (List.mem_append_left _ (ih (by omega)))

/-- The first accepted label covers every additional trial. The entire
tree has s-1 labels, giving an upper bound on the reduced count. -/
theorem retained_bound (r : ℕ) (hh : 0 < h) :
    let s := 2^h
    let G := graph (2*s) (trials s h r)
    G.retained.card ≤ s-1 := by
  let s := 2^h
  let L := trials s h r
  let G := graph (2*s) L
  have unique : Set.InjOn (label L) G.retained := by
    intro p hp q hq eq
    apply G.retained_unique hp hq
    apply G.key_eq_of_raw_eq
    intro b
    simp only [G,graph,eq]
  have subset : G.retained.image (label L) ⊆ (tree s 0 h).toFinset := by
    intro e he
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
    have mem : label L p ∈ L := List.getElem_mem _
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp mem with ok | copy
    · exact ok
    rw [(List.mem_replicate.mp copy).2]
    exact included s hh
  have bound := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injOn unique] at bound
  have size : (tree s 0 h).length + 1 = s := tree_length _ _ _
  change G.retained.card ≤ s-1
  omega

/-! ## Identify the fold with the actual reverse scan -/

variable {n m : ℕ}

def stats (x : GMP.Input) (m i : ℕ) : Stats :=
  let w := (Screen.prefixRun x m i).1.2
  (w.1,(decode m w.2).card,Screen.totalDepth x m i)

private theorem step (x : GMP.Input) (m i : ℕ) :
    (Screen.prefixRun x m (i+1)).1.2 =
      let w := (Screen.prefixRun x m i).1
      (Greedy.offer w.1.1.2 (w.1.2-(i+1)) w.2).1 := by
  simp only [Screen.prefixRun,loop_succ,Screen.step_run]

private theorem chosen (p : Fin m) (w : Greedy.Working) (t : Pair)
    (J : Finset (Fin m)) (bits : w.2 = GMP.mask J) (fresh : p ∉ J) :
    let z := (Greedy.attempt p.val w t).1
    (z.1,(decode m z.2).card) =
      (if (Greedy.passes t).1 then (Greedy.commit w.1 t).1 else w.1,
       (decode m w.2).card + if (Greedy.passes t).1 then 1 else 0) := by
  simp only [Greedy.attempt,Cost.branch]
  by_cases ok : (Greedy.passes t).1 = true
  · simp only [ok,ite_true,Greedy.accept,Cost.bind,Cost.write,ret,bits,Greedy.mask_insert,
      decode_mask,Finset.card_insert_of_notMem fresh]
  simp only [ok,Bool.false_eq_true,ite_false,ret,Nat.add_zero]

theorem stats_step (G : Instance (Fin n) (Fin m)) (hi : i < m) :
    stats (GMP.encode G) m (i+1) =
      visit (stats (GMP.encode G) m i) (raw G ⟨m-(i+1),by omega⟩) := by
  obtain ⟨env,J,⟨bits,c,state⟩,small,_⟩ := Screen.running G i hi.le
  let p : Fin m := ⟨m-(i+1),by omega⟩
  have fresh : p ∉ J := by
    intro hp
    have h := small p hp
    dsimp only [p] at h
    omega
  have read : readPair (GMP.encode G).2 (m-(i+1)) = (raw G p,18) := readPair_eq G p
  let w := (Screen.prefixRun (GMP.encode G) m i).1.2
  let t := (Greedy.plan w.1.2 (Greedy.locate w.1.1 (raw G p)).1).1
  have same := chosen p w t J bits fresh
  have hn : (GMP.encode G).1 = n := rfl
  simp only [stats,step,env,Greedy.offer,Cost.bind,read,visit,Screen.totalDepth,
    Finset.sum_range_succ,hn,state.valid.space]
  have d := congrArg Prod.fst same
  have q := congrArg Prod.snd same
  exact Prod.ext d (Prod.ext q rfl)

private theorem stats_zero (G : Instance (Fin n) (Fin m)) :
    stats (GMP.encode G) m 0 = beginAt n := by
  have bits : Array.replicate m false = GMP.mask (∅ : Finset (Fin m)) := (Greedy.initial G).1
  have empty : Screen.totalDepth (GMP.encode G) m 0 = 0 := by simp [Screen.totalDepth]
  change ((Greedy.start n).1,(decode m (Array.replicate m false)).card,_) = _
  rw [bits,decode_mask,empty]
  rfl

theorem stats_graph {L : List Pair} (fit : Fits n L) :
    stats (GMP.encode (graph n L)) L.length L.length = L.foldl visit (beginAt (n+1)) := by
  have initialSegment (i : ℕ) (hi : i ≤ L.length) :
      stats (GMP.encode (graph n L)) L.length i = (L.take i).foldl visit (beginAt (n+1)) := by
    induction i with
    | zero => simpa using stats_zero (graph n L)
    | succ i ih =>
      rw [stats_step _ hi,ih (by omega),restored fit hi,List.take_succ_eq_append_getElem hi,
        List.foldl_append,List.foldl_cons,List.foldl_nil]
  simpa using initialSegment L.length le_rfl

open Execution in
private theorem scanned (G : Instance (Fin n) (Fin m)) :
    (Screen.run Screen.scan (GMP.encode G)).1.2 =
      (Screen.prefixRun (GMP.encode G) m m).1.2.2 := by
  have size : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  simp only [Screen.scan,Screen.run_bind,Screen.pairs_run,size,Screen.run_output,
    Transfer.run,Screen.sweep,Screen.run_pipe,Screen.start_run,Cost.bind,keep,ReadView.run,
    Cost.alloc,Screen.run_loop,Screen.prefixRun]

private theorem value_of_run {X Y : Type} (p : Screen.P X Y) (x : X) :
    (p.eval x).1 = (Screen.run p x).1 := rfl

private theorem front_stats (G : Instance (Fin n) (Fin m)) :
    ∃ J : Finset (Fin m), G.Feasible J ∧
      (Screen.front.eval (GMP.encode G)).1 =
        ((GMP.encode G,GMP.mask J),Screen.full n m J.card) ∧
      (stats (GMP.encode G) m m).2.1 = J.card := by
  obtain ⟨J,hf,f,_⟩ := Screen.scan_spec G
  obtain ⟨cert,_⟩ := Screen.check_run (GMP.encode G) J
  have hn : (GMP.encode G).1 = n := rfl
  rw [hn] at cert
  refine ⟨J,hf,?_,?_⟩
  · rw [value_of_run Screen.front]
    simp only [Screen.front,Screen.run_pipe,Cost.bind,f,cert]
  simp only [stats,← scanned,f,decode_mask]

/-! ## Exact event count on a miss -/

/-- The reverse greedy test on this valid raw input accepts an optimal
set of s-1 labels, misses the stopping criterion and has the stated charge,
including the final assignment and guard. The same input compresses in
linear time to s-1 labels on at most 2s+1 vertices. -/
theorem certificate (h r : ℕ) (hh : 0 < h) (hr : 0 < r) :
    let s := 2^h
    let L := trials s h r
    let G := graph (2*s) L
    let x := GMP.encode G
    let z := Screen.front.eval x
    Endpoints.Valid (2*s+1) L.length x.2 ∧ L.length = s-1+r ∧
    (decode L.length z.1.1.2).card = s-1 ∧ z.1.2 = false ∧
    Screen.totalDepth x L.length L.length = r*(4*h-2) ∧
    z.2.length + 2 = 31 + 10*(2*s+1) + 96*L.length + 33*(s-1) + 7*(r*(4*h-2)) ∧
    G.retained.card = s-1 ∧ G.active.card ≤ 2*s+1 ∧
    Compressed G (compress x).1 ∧
    (compress x).2 ≤ 106 + 65*(2*s+1) + 605*L.length ∧
    G.Maximum (decode L.length z.1.1.2) := by
  let s := 2^h
  let L := trials s h r
  let G := graph (2*s) L
  let x := GMP.encode G
  let z := Screen.front.eval x
  have pos : 0 < s := by unfold s; positivity
  have size : L.length = s-1+r := by
    have len : (tree s 0 h).length + 1 = s := tree_length _ _ _
    simp only [L,trials,List.length_append,List.length_replicate]
    omega
  obtain ⟨J,hf,retJ,q⟩ := front_stats G
  have report : stats x L.length L.length =
      L.foldl visit (beginAt (2*s+1)) := stats_graph (in_range r hh)
  have bothStats : (stats x L.length L.length).2.1 = s-1 ∧
      (stats x L.length L.length).2.2 = r*(4*h-2) := by
    rw [report]
    exact balanced h r hh
  have count : J.card = s-1 := q.symm.trans bothStats.1
  have maskq : (decode L.length z.1.1.2).card = s-1 := by
    change z.1 = _ at retJ
    rw [retJ]
    exact (congrArg Finset.card (decode_mask J)).trans count
  have miss : z.1.2 = false := by
    change z.1 = _ at retJ
    rw [retJ]
    change Screen.full (2*s+1) L.length J.card = false
    simp only [Screen.full,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    omega
  have depth : Screen.totalDepth x L.length L.length = r*(4*h-2) := bothStats.2
  have price := Screen.exact_price G
  change z.2.length + 2 = 31 + 10*(2*s+1) + 96*L.length +
    33*(decode L.length z.1.1.2).card + 7*Screen.totalDepth x L.length L.length at price
  rw [maskq,depth] at price
  obtain ⟨K,hK,_,ke⟩ := G.representatives_cover hf
  have reduced : G.retained.card = s-1 := le_antisymm (retained_bound r hh)
    (by rw [← count,← ke]; exact Finset.card_le_card hK)
  have optimal : G.Maximum (decode L.length z.1.1.2) := by
    change z.1 = _ at retJ
    rw [retJ]
    change G.Maximum (decode L.length (GMP.mask J))
    rw [decode_mask]
    refine ⟨hf,?_⟩
    intro T good
    obtain ⟨U,hu,_,eq⟩ := G.representatives_cover good
    rw [← eq,count,← reduced]
    exact Finset.card_le_card hu
  obtain ⟨pack,short⟩ := compress_spec G
  exact ⟨Endpoints.encode_valid G,size,maskq,miss,depth,price,reduced,G.active_le,
    pack,short,optimal⟩

/-- Even with r = s² duplicates, the reduced graph has only s-1 labels.
Every compiled continuation is reached, after at least 7 h s² events.
Compression alone takes at most 2000 s² fixed-record operations. -/
theorem long_scan (p : GraphicCode) (h : ℕ) (hh : 0 < h) :
    let s := 2^h
    let L := trials s h (s*s)
    let G := graph (2*s) L
    let x := GMP.encode G
    G.retained.card = s-1 ∧
    (compress x).2 ≤ 2000*(s*s) ∧ Screen.probe x = none ∧
    ((Screen.compile p).eval x).2.length ≥ 7*(s*s*h) + (p.eval x).2.length := by
  let s := 2^h
  let L := trials s h (s*s)
  let G := graph (2*s) L
  let x := GMP.encode G
  have pos : 0 < s := by unfold s; positivity
  obtain ⟨_,size,_,miss,_,price,reduced,_,_,short,_⟩ :=
    certificate h (s*s) hh (Nat.mul_pos pos pos)
  have large : s ≤ s*s := Nat.le_mul_of_pos_right s pos
  change (Screen.front.eval x).1.2 = false at miss
  refine ⟨reduced,?_,?_,?_⟩
  · change (compress x).2 ≤ 106 + 65*(2*s+1) + 605*L.length at short
    change L.length = s-1+s*s at size
    change (compress x).2 ≤ 2000*(s*s)
    omega
  · change Screen.probe x = none
    simp only [Screen.probe,Screen.observe,miss,Bool.false_eq_true,ite_false]
  have depth := Nat.mul_le_mul_left (s*s) (show h ≤ 4*h-2 by omega)
  have orig : (Screen.front.eval x).1.1.1 = x := by
    obtain ⟨_,_,out,_⟩ := Screen.front_spec G
    exact congrArg (fun t => t.1.1) out
  change (Screen.front.eval x).2.length + 2 =
    31 + 10*(2*s+1) + 96*L.length + 33*(s-1) + 7*(s*s*(4*h-2)) at price
  change ((Screen.compile p).eval x).2.length ≥ 7*(s*s*h) + (p.eval x).2.length
  simp only [Screen.execution,miss,Bool.false_eq_true,ite_false,orig,
    List.length_append,List.length_cons]
  omega

/-! ## Separation from the simplify-first bound -/

private theorem product_bound (n m : ℕ) :
    (m : ℝ) * Real.sqrt n * Real.log (2*(n:ℝ)) ≤ 2*m*n := by
  by_cases hn : n = 0
  · simp [hn]
  have positive : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ln : Real.log (2*(n:ℝ)) ≤ 2 * Real.sqrt n := by
    have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 positive)
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    rw [Real.log_sqrt positive.le] at a
    rw [Real.log_mul (by norm_num) positive.ne']
    linarith
  calc
    _ ≤ (m:ℝ)*Real.sqrt n*(2*Real.sqrt n) :=
      mul_le_mul_of_nonneg_left ln (by positivity)
    _ = 2*m*(Real.sqrt n)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt positive.le]

private theorem sparse_budget {s m : ℕ} (G : Instance (Fin (2*s+1)) (Fin m))
    (hs : 0 < s) (hm : m = s-1+s*s) (q : G.retained.card = s-1) :
    Simplified.price G ≤ 11*((s:ℝ)*s) := by
  have base : s ≤ s*s := Nat.le_mul_of_pos_right s hs
  have units : 1+(2*s+1)+m+2*G.retained.card*G.active.card ≤ 11*(s*s) := by
    have u : 2*G.retained.card*G.active.card ≤ 2*s*(2*s+1) :=
      Nat.mul_le_mul (by omega) G.active_le
    rw [show 2*s*(2*s+1) = 4*(s*s)+2*s by ring] at u
    omega
  unfold Simplified.price
  refine (add_le_add le_rfl (product_bound G.active.card G.retained.card)).trans ?_
  exact_mod_cast units

/-- No constant can give the simplify-first bound for this initial
scan. The inequality even subtracts the continuation's own trace.
The comparison uses the price in the statement of GMP.simplified. -/
theorem separation (p : GraphicCode) (C : ℝ) (nonneg : 0 ≤ C) :
    ∃ n m : ℕ, ∃ G : Instance (Fin n) (Fin m),
      let x := GMP.encode G
      G.retained.card ≤ n ∧
      (compress x).2 ≤ 2000*(n+m) ∧ Screen.probe x = none ∧
      C*Simplified.price G + ((p.eval x).2.length : ℝ) <
        (((Screen.compile p).eval x).2.length : ℝ) := by
  obtain ⟨h,tall⟩ := exists_nat_gt (11*C)
  have hh : 0 < h := by
    exact_mod_cast (show (0:ℝ) < (h:ℝ) by linarith)
  let s := 2^h
  let L := trials s h (s*s)
  let G := graph (2*s) L
  let x := GMP.encode G
  have pos : 0 < s := by unfold s; positivity
  obtain ⟨count,compressCost,miss,scan⟩ := long_scan p h hh
  obtain ⟨_,len,_⟩ := certificate h (s*s) hh (Nat.mul_pos pos pos)
  change G.retained.card = s-1 at count
  change L.length = s-1+s*s at len
  refine ⟨2*s+1,L.length,G,?_,?_,miss,?_⟩
  · omega
  · have small : s*s ≤ 2*s+1+L.length := by omega
    exact compressCost.trans (Nat.mul_le_mul_left _ small)
  have exceedsShare : C*Simplified.price G < ((7*(s*s*h) : ℕ) : ℝ) := by
    calc
      _ ≤ C*(11*((s:ℝ)*s)) :=
        mul_le_mul_of_nonneg_left (sparse_budget G pos len count) nonneg
      _ = 11*C*((s:ℝ)*s) := by ring
      _ < (7*(h:ℝ))*((s:ℝ)*s) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := by push_cast; ring
  have actual : (7*(s*s*h)+(p.eval x).2.length : ℕ) ≤ ((Screen.compile p).eval x).2.length :=
    scan
  exact (add_lt_add_of_lt_of_le exceedsShare le_rfl).trans_le (by exact_mod_cast actual)

/-- The extra charge has no uniform linear bound in the raw length. -/
theorem not_linear (p : GraphicCode) (c : ℕ) :
    ∃ n m : ℕ, ∃ G : Instance (Fin n) (Fin m),
      let x := GMP.encode G
      G.retained.card ≤ n ∧
      (compress x).2 ≤ 2000*(n+m) ∧ Screen.probe x = none ∧
      c*(n+m) + (p.eval x).2.length < ((Screen.compile p).eval x).2.length := by
  obtain ⟨n,m,G,b,cost,miss,high⟩ := separation p c (by positivity)
  refine ⟨n,m,G,b,cost,miss,?_⟩
  have small : ((n+m : ℕ) : ℝ) ≤ Simplified.price G := by
    push_cast
    linarith only [Simplified.linear_le G]
  have lower := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) c)
  have strict := lt_of_le_of_lt (add_le_add lower le_rfl) high
  exact_mod_cast strict

private theorem ratio {b c h : ℕ} (less : b < 4*c) (tall : b+2*c < h) :
    let s := 2^h
    b*(s-1+s*s)*Nat.log 2 (2*(s-1)+1) < c*(s*s*(4*h-2)) := by
  let s := 2^h
  have large : h < s := Nat.lt_two_pow_self
  have pos : 0 < s := by omega
  have logs : Nat.log 2 (2*(s-1)+1) ≤ h := by
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ]
    dsimp only [s]
    omega
  have low : b+b*h < c*(4*h-2) := by
    have upper : (b+1)*h ≤ 4*c*h := Nat.mul_le_mul_right _ less
    rw [Nat.add_mul,Nat.one_mul] at upper
    have eq : c*(4*h-2)+c*2 = 4*c*h := by
      rw [← Nat.left_distrib,show 4*h-2+2=4*h by omega]
      ring
    omega
  have small : (s-1)*h ≤ s*s := Nat.mul_le_mul (Nat.sub_le _ _) large.le
  calc
    _ ≤ b*(s-1+s*s)*h := Nat.mul_le_mul_left _ logs
    _ = b*((s-1)*h)+b*(s*s*h) := by ring
    _ ≤ b*(s*s)+b*(s*s*h) := Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _
    _ = s*s*(b+b*h) := by ring
    _ < s*s*(c*(4*h-2)) := Nat.mul_lt_mul_of_pos_left low (Nat.mul_pos pos pos)
    _ = _ := by ring

/-- The coefficient 4 for strict parent steps cannot be lowered.
For every rational b/c below 4 there are examples with arbitrarily
many surviving types exceeding (b/c) M floor(log₂(2k+1)), where
M is the original number of pairs and k is the retained count. -/
theorem sharp_depth (b c : ℕ) (less : b < 4*c) (B : ℕ) :
    ∃ n m : ℕ, ∃ G : Instance (Fin n) (Fin m),
      B < G.retained.card ∧
      b*m*Nat.log 2 (2*G.retained.card+1) <
        c*Screen.totalDepth (GMP.encode G) m m := by
  let h := B+b+2*c+1
  let s := 2^h
  let L := trials s h (s*s)
  let G := graph (2*s) L
  have hh : 0 < h := Nat.succ_pos _
  have large : h < s := Nat.lt_two_pow_self
  have pos : 0 < s := hh.trans large
  obtain ⟨_,size,_,_,depth,_,kept,_⟩ := certificate h (s*s) hh (Nat.mul_pos pos pos)
  change L.length = s-1+s*s at size
  change G.retained.card = s-1 at kept
  change Screen.totalDepth (GMP.encode G) L.length L.length = s*s*(4*h-2) at depth
  refine ⟨2*s+1,L.length,G,?_,?_⟩
  · rw [kept]
    omega
  rw [depth,kept,size]
  exact ratio (h := h) less (by omega)


#print axioms certificate
#print axioms separation
#print axioms not_linear
#print axioms sharp_depth

end GMP.RawScan
