import GMP.Tree.Chart

/-!
# Intervals in an iterative preorder traversal

An unfinished vertex has an open right end. This convention lets us state
the same descendant relation before and after a pop. On a push only the
new vertex is added to the old open intervals.
-/

namespace GMP.Tree

open Finset

structure Tour (n : ℕ) where
  seen : Finset (Fin n)
  stack : List (Fin n)
  rank : Fin n → ℕ
  stop : Fin n → ℕ

namespace Tour

variable {n : ℕ} {t : Tour n} {v x y : Fin n} {l : List (Fin n)}

def empty (n : ℕ) : Tour n := ⟨∅,[],fun _ => 0,fun _ => 0⟩

def Done (t : Tour n) (x : Fin n) := x ∈ t.seen ∧ x ∉ t.stack

def Below (t : Tour n) (x y : Fin n) :=
  t.rank x ≤ t.rank y ∧ (x ∈ t.stack ∨ t.rank y < t.stop x)

def span (t : Tour n) (x : Fin n) := (t.rank x,t.stop x)

def enter (t : Tour n) (v : Fin n) : Tour n where
  seen := insert v t.seen
  stack := v :: t.stack
  rank := Function.update t.rank v t.seen.card
  stop := t.stop

def leave (t : Tour n) (v : Fin n) (l : List (Fin n)) : Tour n where
  seen := t.seen
  stack := l
  rank := t.rank
  stop := Function.update t.stop v t.seen.card

structure Ordered (t : Tour n) : Prop where
  seen : ∀ x ∈ t.stack, x ∈ t.seen
  bound : ∀ x ∈ t.seen, t.rank x < t.seen.card
  inj : ∀ x ∈ t.seen, ∀ y ∈ t.seen, t.rank x = t.rank y → x = y
  desc : t.stack.Pairwise (fun x y => t.rank y < t.rank x)
  closed : ∀ x, t.Done x → t.rank x < t.stop x ∧ t.stop x ≤ t.seen.card
  prior : ∀ x, t.Done x → ∀ y ∈ t.stack, t.rank x ≤ t.rank y → t.stop x ≤ t.rank y

theorem empty_ordered (n : ℕ) : (empty n).Ordered := by
  constructor <;> simp [empty,Done]

theorem Ordered.nodup (h : t.Ordered) : t.stack.Nodup :=
  h.desc.imp (by intro a b hab eq; subst b; omega)

theorem Ordered.active (h : t.Ordered) (hx : x ∈ t.seen) (hy : y ∈ t.stack) :
    t.Below x y ↔ x ∈ t.stack ∧ t.rank x ≤ t.rank y := by
  constructor
  · rintro ⟨le,mem|lt⟩
    · exact ⟨mem,le⟩
    · exact ⟨by
        by_contra hm
        exact lt.not_ge (h.prior x ⟨hx,hm⟩ y hy le),le⟩
  · exact fun h => ⟨h.2,Or.inl h.1⟩

theorem Ordered.top (h : t.Ordered) (head : t.stack = v :: l) (hx : x ∈ t.seen) :
    t.Below x v ↔ x ∈ t.stack := by
  have inStack : v ∈ t.stack := by simp [head]
  rw [h.active hx inStack]
  refine and_iff_left_of_imp ?_
  intro mem
  rw [head,List.mem_cons] at mem
  rcases mem with rfl|m
  · exact le_rfl
  have hp := h.desc
  rw [head,List.pairwise_cons] at hp
  exact (hp.1 x m).le

theorem Ordered.antisymm (h : t.Ordered) (hx : x ∈ t.seen) (hy : y ∈ t.seen)
    (f : t.Below x y) (g : t.Below y x) : x = y :=
  h.inj x hx y hy (le_antisymm f.1 g.1)

theorem Ordered.final (h : t.Ordered) (nil : t.stack = []) (hx : x ∈ t.seen) :
    interval (t.span x) t.seen.card :=
  h.closed x ⟨hx,by simp [nil]⟩

theorem final_below (nil : t.stack = []) :
    t.Below x y ↔ inside (t.span x) (t.rank y) := by
  simp [Below,nil,inside,span]

theorem old_ne (fresh : v ∉ t.seen) (hx : x ∈ t.seen) : x ≠ v := by
  rintro rfl
  contradiction

theorem old_rank (fresh : v ∉ t.seen) (hx : x ∈ t.seen) :
    (t.enter v).rank x = t.rank x :=
  Function.update_of_ne (old_ne fresh hx) _ _

@[simp] theorem new_rank (t : Tour n) (v : Fin n) :
    (t.enter v).rank v = t.seen.card := by simp [enter]

theorem old_stack (fresh : v ∉ t.seen) (hx : x ∈ t.seen) :
    x ∈ (t.enter v).stack ↔ x ∈ t.stack := by simp [enter,old_ne fresh hx]

theorem done_enter (fresh : v ∉ t.seen) : (t.enter v).Done x ↔ t.Done x := by
  by_cases eq : x = v
  · simp [Done,enter,eq,fresh]
  simp [Done,enter,eq]

theorem below_enter (fresh : v ∉ t.seen) (hx : x ∈ t.seen) (hy : y ∈ t.seen) :
    (t.enter v).Below x y ↔ t.Below x y := by
  rw [Below,Below,old_stack fresh hx,old_rank fresh hx,old_rank fresh hy]
  rfl

theorem Ordered.below_new (h : t.Ordered) (fresh : v ∉ t.seen) (hx : x ∈ t.seen) :
    (t.enter v).Below x v ↔ x ∈ t.stack := by
  rw [Below,new_rank,old_stack fresh hx,old_rank fresh hx]
  have hr := h.bound x hx
  by_cases mem : x ∈ t.stack
  · exact iff_of_true ⟨hr.le,.inl mem⟩ mem
  have hc := (h.closed x ⟨hx,mem⟩).2
  exact iff_of_false (fun h => (h.2.elim mem hc.not_gt)) mem

theorem Ordered.new_below (h : t.Ordered) (fresh : v ∉ t.seen) (hx : x ∈ t.seen) :
    ¬ (t.enter v).Below v x := by
  intro le
  have lt := h.bound _ hx
  exact lt.not_ge (by simpa only [new_rank,old_rank fresh hx] using le.1)

theorem enter_self (t : Tour n) (v : Fin n) : (t.enter v).Below v v :=
  ⟨le_rfl,.inl (by simp [enter])⟩

theorem Ordered.enter (h : t.Ordered) (fresh : v ∉ t.seen) : (t.enter v).Ordered := by
  have card : (t.enter v).seen.card = t.seen.card+1 := card_insert_of_notMem fresh
  have old (x : Fin n) (hx : x ∈ t.seen) : (t.enter v).rank x < t.seen.card :=
    (old_rank fresh hx).trans_lt (h.bound _ hx)
  constructor
  · simp only [Tour.enter,List.mem_cons,mem_insert]
    rintro x (eq|mem)
    · exact .inl eq
    · exact .inr (h.seen x mem)
  · intro x hx
    rw [card]
    rcases mem_insert.mp hx with rfl|hx
    · simp
    exact Nat.lt_succ_of_lt (old x hx)
  · intro x hx y hy eq
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · rfl
    · rw [new_rank] at eq
      exact ((old _ hy').ne eq.symm).elim
    · rw [new_rank] at eq
      exact ((old _ hx').ne eq).elim
    rw [old_rank fresh hx',old_rank fresh hy'] at eq
    exact h.inj _ hx' _ hy' eq
  · change (v :: t.stack).Pairwise _
    rw [List.pairwise_cons]
    refine ⟨fun x hx => by rw [new_rank]; exact old x (h.seen _ hx),?_⟩
    exact h.desc.imp_of_mem (@fun x y hx hy lt => by
      rw [old_rank fresh (h.seen x hx),old_rank fresh (h.seen y hy)]
      exact lt)
  · intro x hx
    have prior := (done_enter fresh).mp hx
    rw [old_rank fresh prior.1,card]
    exact ⟨(h.closed _ prior).1,(h.closed _ prior).2.trans (Nat.le_succ _)⟩
  · intro x hx y hy le
    have prior := (done_enter fresh).mp hx
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [new_rank]
      exact (h.closed x prior).2
    rw [old_rank fresh prior.1,old_rank fresh (h.seen _ hy)] at le
    rw [old_rank fresh (h.seen _ hy)]
    exact h.prior _ prior _ hy le

theorem Ordered.done_leave (h : t.Ordered) (head : t.stack = v :: l) :
    (t.leave v l).Done x ↔ x = v ∨ t.Done x := by
  have nd := h.nodup
  rw [head,List.nodup_cons] at nd
  have mem : v ∈ t.seen := h.seen _ (by simp [head])
  by_cases eq : x = v
  · simp [Done,leave,eq,mem,nd.1]
  simp [Done,leave,head,eq]

theorem Ordered.below_leave (h : t.Ordered) (head : t.stack = v :: l)
    (hy : y ∈ t.seen) :
    (t.leave v l).Below x y ↔ t.Below x y := by
  by_cases eq : x = v
  · simp [Below,leave,head,eq,h.bound _ hy]
  simp [Below,leave,head,eq]

theorem Ordered.leave (h : t.Ordered) (head : t.stack = v :: l) :
    (t.leave v l).Ordered := by
  have hd := h.desc
  rw [head,List.pairwise_cons] at hd
  have mem : v ∈ t.seen := h.seen _ (by simp [head])
  refine ⟨fun x hx => h.seen _ (by rw [head]; exact List.mem_cons_of_mem v hx),
    h.bound,h.inj,hd.2,?_,?_⟩
  · intro x hx
    rcases (h.done_leave head).mp hx with rfl|hx'
    · simp [Tour.leave,h.bound _ mem]
    have ne : x ≠ v := by
      intro eq
      exact hx'.2 (by simp [head,eq])
    simp [Tour.leave,ne,h.closed _ hx']
  · intro x hx y hy le
    rcases (h.done_leave head).mp hx with rfl|hx'
    · exact ((hd.1 _ hy).not_ge le).elim
    have ne : x ≠ v := by
      intro eq
      exact hx'.2 (by simp [head,eq])
    have inStack : y ∈ t.stack := by rw [head]; exact List.mem_cons_of_mem _ hy
    simpa only [Tour.leave,Function.update_of_ne ne] using h.prior _ hx' _ inStack le

end Tour
end GMP.Tree
