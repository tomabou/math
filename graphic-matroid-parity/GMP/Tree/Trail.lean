import GMP.Tree.Inbox

/-!
# Traversal states, component maxima and the instruction bound

The outer scan runs downwards. Every undiscovered vertex is strictly
below the scan boundary, and each representative already encountered
is at least that boundary. The potential counts remaining candidates,
unfinished vertices, and unprocessed directed incidences. Every
non-idle transition decreases it by one.
-/

namespace GMP.Tree

open Finset

structure Trail (n m : ℕ) where
  w : Stage n m
  q : Inbox n m
  left : ℕ

namespace Trail

variable {n m : ℕ} {a : Trail n m} {G : Instance (Fin n) (Fin m)}
  {S : Finset (Edge m)} {e : Edge m} {u v : Fin n} {l : List (Fin n)}
  {q : Inbox n m} {r : Entries n m}

def init (q : Inbox n m) : Trail n m := ⟨Stage.empty n m,q,n⟩

def skip (a : Trail n m) : Trail n m := {a with left := a.left-1}

def start (a : Trail n m) (v : Fin n) : Trail n m :=
  ⟨a.w.root v,a.q,a.left-1⟩

def discard (a : Trail n m) (u : Fin n) (r : Entries n m) : Trail n m :=
  {a with q := Function.update a.q u r}

def follow (a : Trail n m) (u v : Fin n) (e : Edge m) (r : Entries n m) : Trail n m :=
  ⟨a.w.child u v e,Function.update a.q u r,a.left⟩

def pop (a : Trail n m) (v : Fin n) (l : List (Fin n)) : Trail n m :=
  {a with w := a.w.leave v l}

def weight (a : Trail n m) :=
  a.left + (n - a.w.t.seen.card) + a.w.t.stack.length + a.q.size

structure Valid (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) (a : Trail n m) : Prop where
  sound : Stage.Sound G S a.w
  inbox : Delivery G S a.w a.q
  left : a.left ≤ n
  small : ∀ x ∉ a.w.t.seen, x.val < a.left
  large : ∀ x ∈ a.w.t.seen, a.left ≤ (a.w.c x).val

theorem valid_init (h : Inbox.Offers G S q) : Valid G S (init q) :=
  ⟨Stage.sound_empty _ _,Delivery.init h,le_rfl,fun x _ => x.isLt,
    by simp [init,Stage.empty,Tour.empty]⟩

theorem weight_init (q : Inbox n m) : (init q).weight = 2*n+q.size := by
  simp [weight,init,Stage.empty,Tour.empty,two_mul]

theorem finished (h : Valid G S a) (zero : a.left = 0) (nil : a.w.t.stack = []) :
    ∀ x, a.w.t.Done x := by
  intro x
  refine ⟨?_,by simp [nil]⟩
  by_contra miss
  have := h.small _ miss
  omega

theorem weight_zero (zero : a.weight = 0) : a.left = 0 ∧ a.w.t.stack = [] := by
  unfold weight at zero
  exact ⟨by omega,List.length_eq_zero_iff.mp (by omega)⟩

theorem subset_card (fresh : v ∉ a.w.t.seen) : a.w.t.seen.card < n := by
  have h := card_le_univ (insert v a.w.t.seen)
  rw [Fintype.card_fin,card_insert_of_notMem fresh] at h
  exact h

theorem next_small (h : Valid G S a) (eq : a.left = v.val+1)
    (x : Fin n) (miss : x ∉ a.w.t.seen) (ne : x ≠ v) : x.val < a.left-1 := by
  have := h.small _ miss
  have diff : x.val ≠ v.val := fun e => ne (Fin.ext e)
  omega

theorem Valid.skip (h : Valid G S a) (eq : a.left = v.val+1) (seen : v ∈ a.w.t.seen) :
    Valid G S a.skip ∧ a.skip.weight+1 = a.weight := by
  refine ⟨⟨h.sound,h.inbox,(Nat.sub_le _ _).trans h.left,?_,?_⟩,?_⟩
  · exact fun x miss => next_small h eq x miss (by rintro rfl; contradiction)
  · exact fun _ mem => (Nat.sub_le _ _).trans (h.large _ mem)
  simp only [weight,Trail.skip]
  omega

theorem Valid.start (h : Valid G S a) (eq : a.left = v.val+1) (nil : a.w.t.stack = [])
    (fresh : v ∉ a.w.t.seen) :
    Valid G S (a.start v) ∧ (a.start v).weight+1 = a.weight := by
  refine ⟨⟨h.sound.root nil fresh,h.inbox.root fresh,(Nat.sub_le _ _).trans h.left,?_,?_⟩,?_⟩
  · intro x miss
    exact next_small h eq x (fun mem => miss (mem_insert_of_mem mem))
      (fun e => miss (mem_insert.mpr (.inl e)))
  · intro x mem
    change a.left-1 ≤ (a.w.c x).val
    rcases mem_insert.mp mem with e|old
    · rw [e,h.sound.colors.unused _ fresh,eq]
      omega
    exact (Nat.sub_le _ _).trans (h.large _ old)
  have := subset_card fresh
  simp only [weight,Trail.start,Stage.root,Tour.enter,card_insert_of_notMem fresh,
    List.length_cons]
  omega

theorem Valid.discard (h : Valid G S a) (head : a.w.t.stack = u :: l)
    (top : a.q u = (v,e)::r) (sv : v ∈ a.w.t.seen) :
    Valid G S (a.discard u r) ∧ (a.discard u r).weight+1 = a.weight := by
  have ord := h.sound.ord
  have same := h.inbox.seen_same (e := e) ord h.sound.colors head (by simp [top]) sv
  have su := ord.seen u (by simp [head])
  refine ⟨⟨h.sound,h.inbox.pop su sv same top,h.left,h.small,h.large⟩,?_⟩
  simp only [weight,Trail.discard,Inbox.size_pop top]
  omega

theorem Valid.follow (h : Valid G S a) (head : a.w.t.stack = u :: l)
    (top : a.q u = (v,e)::r) (fresh : v ∉ a.w.t.seen) :
    Valid G S (a.follow u v e r) ∧ (a.follow u v e r).weight+1 = a.weight := by
  have su := h.sound.ord.seen u (by simp [head])
  have below : v ≤ a.w.c u := (h.small _ fresh).le.trans (h.large _ su)
  obtain ⟨he,d⟩ := h.inbox.valid u v e (by simp [top])
  have trail := h.inbox.child fresh u e
  have same : (a.w.child u v e).c u = (a.w.child u v e).c v := by
    simp [Stage.child,Tour.old_ne fresh su]
  refine ⟨⟨h.sound.child head fresh below he d,
    trail.pop (mem_insert_of_mem su) (mem_insert_self _ _) same top,h.left,
    fun _ miss => h.small _ (fun mem => miss (mem_insert_of_mem mem)),?_⟩,?_⟩
  · intro x mem
    change a.left ≤ (Function.update a.w.c v (a.w.c u) x).val
    rcases mem_insert.mp mem with eq|old
    · rw [eq,Function.update_self]
      exact h.large _ su
    rw [Function.update_of_ne (Tour.old_ne fresh old)]
    exact h.large _ old
  have := subset_card fresh
  simp only [weight,Trail.follow,Stage.child,Tour.enter,card_insert_of_notMem fresh,
    List.length_cons,Inbox.size_pop top]
  omega

theorem Valid.pop (h : Valid G S a) (head : a.w.t.stack = v :: l)
    (nil : a.q v = []) :
    Valid G S (a.pop v l) ∧ (a.pop v l).weight+1 = a.weight := by
  refine ⟨⟨h.sound.leave head,h.inbox.leave h.sound.ord head nil,h.left,h.small,h.large⟩,?_⟩
  simp only [weight,Trail.pop,Stage.leave,Tour.leave,head,List.length_cons]
  omega

end Trail
end GMP.Tree
