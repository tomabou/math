import GMP.Time.Search.DeckCases
import GMP.Time.Search.RadixPrice
import GMP.Time.Search.LineStart

/-!
# The day scheduler and its two measures
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

structure Model where
  row : Row
  heap : Queue
  used : ℕ
  list : List ℕ
  bag : Multiset ℕ

variable {g g' : Model}

namespace Model

variable (g : Model)
def data : Pad := make g.row g.used g.heap
def keys (x : ℕ) := x ∈ g.list ∨ x ∈ g.bag
def steps := g.list.length + g.bag.card
def credit (n : ℕ) := (12+20*Time.width n)*g.bag.card

def next (l : List ℕ) : Model := {g with list := l, row := (advance g.row).1}
def pop (r : Multiset ℕ) : Model := {g with bag := r, heap := delete g.heap}

end Model

structure Good (n : ℕ) (g : Model) : Prop where
  static : Stays g.row g.list
  order : g.list.Pairwise (· ≤ ·)
  active : Holds n g.used g.heap g.bag
  used : g.used ≤ n
  length : g.bag.card ≤ g.used
  positive : ∀ x, g.keys x → x ≠ 0

structure Pop (n : ℕ) (g g' : Model) (x c : ℕ) : Prop where
  good : Good n g'
  clear : g'.used = g.used
  steps : g'.steps + 1 = g.steps
  charged : c + g'.credit n ≤ 13 + g.credit n
  keys : ∀ y, g.keys y ↔ y = x ∨ g'.keys y
  least : ∀ y, g.keys y → x ≤ y

theorem Pop.mem (p : Pop n g g' x c) : g.keys x := (p.keys _).mpr (.inl rfl)
theorem Pop.before (p : Pop n g g' x c) (k : g'.keys y) : g.keys y :=
  (p.keys _).mpr (.inr k)

theorem Good.step (h : Good n g) (e : g.list = x::l) (k : c ≤ 13)
    (w : front g.heap = 0 ∨ x < front g.heap) : Pop n g (g.next l) x c := by
  have p := h.order
  have s := h.static
  rw [e] at p s
  have f : ∀ y, g.keys y ↔ y = x ∨ (g.next l).keys y := by
    simp [Model.keys,Model.next,e,or_assoc]
  refine ⟨⟨s.advance,p.tail,h.active,h.used,h.length,
    fun _ r => h.positive _ ((f _).mpr (.inr r))⟩,rfl,?_,?_,f,?_⟩
  · simp only [Model.steps,Model.next,e,List.length_cons]
    omega
  · exact Nat.add_le_add_right k _
  intro y m
  rcases m with a|a
  · rw [e,List.mem_cons] at a
    exact a.elim (fun t => t.ge) ((List.pairwise_cons.mp p).1 y)
  have k := hit h.active h.used a
  unfold first at k
  omega

theorem Good.pop (h : Good n g) (e : g.bag = first g.heap ::ₘ s)
    (k : c ≤ 25+20*Time.width n)
    (a : Holds n g.used (delete g.heap) s)
    (w : value g.list = 0 ∨ front g.heap ≤ value g.list) :
    Pop n g (g.pop s) (first g.heap) c := by
  have f : ∀ y, g.keys y ↔ y = first g.heap ∨ (g.pop s).keys y := by
    simp [Model.keys,Model.pop,e,or_left_comm]
  have b := h.length
  rw [e,Multiset.card_cons] at b
  refine ⟨⟨h.static,h.order,a,h.used,by exact (Nat.le_succ _).trans b,
    fun _ r => h.positive _ ((f _).mpr (.inr r))⟩,rfl,?_,?_,f,?_⟩
  · simp only [Model.steps,Model.pop,e,Multiset.card_cons]
    omega
  · simp only [Model.credit,Model.pop,e,Multiset.card_cons,Nat.mul_succ]
    omega
  intro y p
  rcases p with p | p
  · have ord := h.order
    cases s : g.list with
    | nil => rw [s] at p; exact (List.not_mem_nil p).elim
    | cons i t =>
      have yx : i ≠ 0 := h.positive i (.inl (by rw [s]; exact .head _))
      rw [s] at p ord w
      have le : i ≤ y := by
        rcases List.mem_cons.mp p with rfl | m
        · exact le_rfl
        exact (List.pairwise_cons.mp ord).1 _ m
      change i = 0 ∨ front g.heap ≤ i at w
      unfold first
      omega
  exact (hit h.active h.used p).2

end GMP.Search.Deck

/-!
# Minimum extraction with a single static or heap charge
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

variable {g g' : Model}

theorem Good.dynamic (h : Good n g) (p : 0 < front g.heap)
    (w : value g.list = 0 ∨ front g.heap ≤ value g.list) :
    ∃ y u d, pick g.data = ((u.data,y),d) ∧ Pop n g u y d := by
  obtain ⟨r,k,e,t⟩ := taken h.active h.used p
  obtain ⟨d,q,v⟩ := chooseHeap h.static p w g.used
  exact ⟨first g.heap,g.pop r,d,q,h.pop e (by omega) k w⟩

theorem Good.extract (h : Good n g) :
    ((∀ x, ¬g.keys x) ∧ pick g.data = ((g.data,0),8)) ∨
    ∃ y u d, pick g.data = ((u.data,y),d) ∧ Pop n g u y d := by
  have a := h.static
  cases k : g.list with
  | nil =>
    by_cases m : front g.heap = 0
    · have e := (front_zero h.active h.used).mp m
      rw [k] at a
      exact .inl ⟨by simp [Model.keys,k,e],empty a m _⟩
    exact .inr (h.dynamic (Nat.pos_of_ne_zero m) (.inl (by rw [k]; rfl)))
  | cons x l =>
    have n₁ := h.positive x (.inl (by rw [k]; exact .head _))
    right
    by_cases z : front g.heap = 0 ∨ x < front g.heap
    · rw [k] at a
      obtain ⟨c,t,b⟩ := chooseList a n₁ z g.used
      exact ⟨x,g.next l,c,t,h.step k b z⟩
    exact h.dynamic (by omega) (.inr (by rw [k]; exact Nat.le_of_not_gt (not_or.mp z).2))

def push (z : Pad × ℕ) : Run Pad :=
  Cost.bind (Cost.add z.2 1) fun y =>
  Cost.bind (Cost.add z.1.2.1 1) fun t =>
  Cost.bind (Cost.frame Tournament.update ((z.1.1,t),z.1.2.2,z.1.2.1,y)) fun v =>
  ret (v.1.1,v.1.2,v.2)

theorem push_checked : Checked Bit push := by certify_cost [Tournament.update_checked]

def Model.push (g : Model) (x : ℕ) : Model :=
  {g with used := g.used+1, heap := (Tournament.update (g.heap,g.used,x+1)).1, bag := g.bag+{x}}

theorem push_eq (g : Model) (x : ℕ) : push (g.data,x) =
    ((g.push x).data,1+(1+((Tournament.update (g.heap,g.used,x+1)).2+0+1)+1)+1) := rfl

theorem keys_push (g : Model) (x y : ℕ) : (g.push x).keys y ↔ y = x ∨ g.keys y := by
  simp [Model.keys,Model.push,or_comm,or_left_comm]

theorem Good.push (h : Good n g) (m : g.used < n) (p : x ≠ 0) :
    Good n (g.push x) ∧ (Deck.push (g.data,x)).2+(g.push x).credit n ≤
      g.credit n + 26 + 40*Time.width n := by
  obtain ⟨k,b⟩ := h.active.snoc m x
  have z := h.length
  refine ⟨⟨h.static,h.order,k,m,?_,?_⟩,?_⟩
  · simpa [Model.push] using (Nat.succ_le_succ z)
  · intro y t
    exact ((keys_push _ _ _).mp t).elim (fun k => k.symm ▸ p) (h.positive _)
  rw [push_eq]
  simp only [Model.credit,Model.push,Multiset.card_add,Multiset.card_singleton,Nat.mul_succ]
  omega

end GMP.Search.Deck

/-!
# Opening a day with no scan over all potential labels
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

variable {g g' : Model}

def Model.idle (g : Model) := ∀ x, ¬g.keys x
def Model.install (g : Model) (v : Array ℕ) : Model :=
  { g with list := v.toList, row := (v,0) }

theorem Model.idle.list (k : g.idle) : g.list = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun x t => k x (.inl t)

theorem Model.idle.bag (k : g.idle) : g.bag = 0 := by
  by_contra t
  obtain ⟨x,w⟩ := Multiset.exists_mem_of_ne_zero t
  exact k x (.inr w)

theorem installed (k : g.idle) (v : Array ℕ) (x : ℕ) :
    (g.install v).keys x ↔ x ∈ v := by simp [Model.install,Model.keys,k.bag]

theorem Good.install (h : Good n g) (k : g.idle)
    (p : v.toList.Pairwise (· ≤ ·)) (v₀ : ∀ x ∈ v, x ≠ 0) : Good n (g.install v) :=
  ⟨initial _,p,h.active,h.used,h.length,fun _ q => v₀ _ ((installed k _ _).mp q)⟩

def vacant (n : ℕ) : Model := ⟨(#[],0),(fresh n).1,0,[],0⟩
def start (n : ℕ) : Run Pad :=
  Cost.bind (fresh n) fun q =>
  Cost.bind (Cost.extend q 0 0) fun a =>
  ret ((a.2,0),0,a.1)

theorem start_checked : Checked Bit start := by
  certify_cost [fresh_checked]

theorem start_spec (n : ℕ) :
    (start n).1 = (vacant n).data ∧ Good n (vacant n) ∧ (vacant n).idle ∧
      (vacant n).credit n = 0 ∧ (start n).2 ≤ 23+37*n := by
  have f : (vacant n).idle := by simp [Model.idle,Model.keys,vacant]
  refine ⟨rfl,⟨initial _,.nil,empty_holds _,Nat.zero_le _,Nat.zero_le _,
    fun _ k => (f _ k).elim⟩,f,by simp [Model.credit,vacant],?_⟩
  have t := (fresh_spec n).2
  simp only [start,Cost.bind,Cost.extend,Cost.alloc,ret]
  omega

theorem idle_steps (k : g.idle) : g.steps = 0 := by simp [Model.steps,k.list,k.bag]

def bound (z : Pad) :=
  Cost.bind (left z.1) fun t =>
  Cost.bind (Cost.add t z.2.1) fun m =>
  Cost.add m 1

theorem bound_expr : Expr Bit bound := by certify_cost [left_expr]

theorem Good.bound (h : Good n g) :
    g.steps + 1 ≤ (Deck.bound g.data).1 ∧ (Deck.bound g.data).2 = 7 := by
  simp only [Deck.bound,Model.data,make,Cost.bind,h.static.left,Cost.add]
  exact ⟨Nat.succ_le_succ (Nat.add_le_add_left h.length _),trivial⟩

end GMP.Search.Deck

/-!
# Draining the static day list
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

variable {g g' : Model}

variable {m : ℕ} {H : Hub.Sheet ℕ}

abbrev Draw := Street.Pair × Pouch.Bags ℕ × Pad

def commence (z : Draw) : Run (Pouch.Bags ℕ × Pad) :=
  Cost.bind (Cost.frame (Pouch.drain 0) ((z.1.1,z.2.2),z.2.1,z.1.2)) fun u =>
  Cost.bind (Cost.frame Radix.sort ((u.2.1,u.1.2.2),u.1.1,u.2.2)) fun p =>
  ret (p.1.1,(p.2,0),p.1.2)

theorem begin_checked : Checked Bit commence := by
  certify_cost [Pouch.drain_checked 0 .index,Radix.sort_checked]

theorem header_reset (h : Line.Header b m H) (p : d < m) : Line.Header b m (H.reset d) :=
  ⟨h.ready.reset p,fun _ _ t => h.static ((Tray.erased _ _ _ _).mp t).2⟩

attribute [local irreducible] Radix.sort Radix.run
theorem begin_spec (h : Line.Header b m H) (k : Good n g) (idle : g.idle) (p : d < m)
    (w : 0 < r) (a : m ≤ Radix.limit r) :
    ∃ g' fee, commence ((r,d),H.data,g.data) = (((H.reset d).data,g'.data),fee) ∧
      Line.Header b m (H.reset d) ∧ Good n g' ∧ (∀ x, g'.keys x ↔ x ∈ H.rows d) ∧
      g'.used = g.used ∧ g'.credit n = g.credit n ∧ g'.steps = (H.rows d).length ∧
      Line.count m (H.reset d) + g'.steps = Line.count m H ∧
      fee ≤ 6880+3968*r+19401*g'.steps := by
  let v := (H.rows d).toArray
  let q := Radix.sort (r,v)
  have m₀ : ∀ x ∈ v, x < Radix.limit r := by
    intro x l
    exact (h.static (d:=d) (by simpa [v] using l : x ∈ H.rows d)).1.2.trans_le a
  obtain ⟨g₁,g₂,c₁⟩ := Radix.sort_spec w m₀
  change q.1.toList.Perm v.toList at g₁
  have mem : ∀ x, x ∈ q.1 ↔ x ∈ H.rows d := fun x => by
    simpa [v] using (g₁.mem_iff (a:=x))
  have z := k.install idle g₂ (fun _ e => (h.static ((mem _).mp e)).2.1)
  have t : (g.install q.1).steps = (H.rows d).length := by
    rw [Model.steps,Model.install]
    simp only [g₁.length_eq,v,idle.bag,Multiset.card_zero,Nat.add_zero]
  refine ⟨g.install q.1,93+9*(H.rows d).length+(q.2+0+1)+1,?_,header_reset h p,z,
    fun x => (installed idle q.1 x).trans (mem x),rfl,rfl,t,?_,?_⟩
  · simp only [commence,Cost.bind,Cost.frame,Hub.drain_spec 0 h.ready p,ret]
    rfl
  · rw [t]
    exact Pouch.mass_erase _ p
  change q.2 ≤ 6785 + 3968*r + 19392*v.size at c₁
  have len : v.size = (H.rows d).length := List.size_toArray
  omega

end GMP.Search.Deck

