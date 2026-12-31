import Rank2.Forest.BfsLayers

/-! Visit one directed edge and consume one cell of the adjacency list. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Scan
variable [NeZero m] {s : Scan m} {v : Fin m} {E : Fin m → Fin m → Prop}

theorem State.visit (h : State E s) (hc : Closed E s) (ht : s.front < s.back)
    (he : E s.top v) (hr : E v s.top) :
    State E (s.visit v) ∧ s.Grows (s.visit v) ∧ (s.visit v).Good s.top v := by
  have hu := h.queue.current ht
  unfold Scan.visit
  cases hv : (s.label v).seen with
  | false =>
    have hn := h.queue.fresh hv ht
    refine ⟨⟨h.queue.add hv _ _ _,h.law.discover hv hu he,h.layer.discover h.queue ht hv⟩,
      grows_add hv _ _ _,?_⟩
    change (s.discover v).Good s.top v
    constructor <;> simp [Scan.discover,label_add_ne (show s.top ≠ v from hn),hu]
  | true =>
    simp only [↓reduceIte]
    have ho := h.agree hc hv hr
    have hd := h.layer.cap ht v hv ho
    split
    · next h₁ =>
      have hd' := le_antisymm hd h₁.1
      refine ⟨⟨h.queue.change _ _,h.law.change ⟨hu,ho.symm⟩ he hd' h₁.2,h.layer.change _ _⟩,
        change_grows _ h₁.2,?_⟩
      constructor
      · exact (change_seen ..).trans hu
      · exact (change_seen ..).trans hv
      · rw [change_root,change_root,ho]
      · rw [change_depth,change_depth]
        exact hd
      · intro _
        simp [change]
    · next h₁ =>
      refine ⟨h,Grows.of_label fun _ _ => rfl,hu,hv,ho.symm,hd,?_⟩
      intro h₂
      exact le_of_not_ge fun hu' => h₁ ⟨h₂.ge,hu'⟩

theorem get_visit (q : s.Queue) (v : Fin m) {i : ℕ} (hi : i < s.back) :
    (s.visit v).get i = s.get i := by
  unfold visit
  split
  · split <;> rfl
  · next h =>
    rw [discover,get_before (q.room (Bool.eq_false_iff.mpr h)) hi]

theorem front_visit (s : Scan m) (v : Fin m) : (s.visit v).front = s.front := by
  unfold visit
  split
  · split <;> rfl
  · rfl

theorem next_visit (s : Scan m) (v : Fin m) : (s.visit v).next = s.next := by
  unfold visit
  split
  · split <;> rfl
  · rfl

theorem get_scanRoot (q : s.Queue) {i : ℕ} (hi : i < s.back) :
    s.scanRoot.get i = s.get i := by
  unfold scanRoot
  split
  · dsimp only
    split
    · rfl
    · next h =>
      exact get_before (q.room (Bool.eq_false_iff.mpr h)) hi (slot s.next) (slot s.next) (slot s.next) 0
  · rfl

theorem front_scanRoot (s : Scan m) : s.scanRoot.front = s.front := by
  unfold scanRoot
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem next_scanRoot (h : s.next < m) : s.scanRoot.next = s.next + 1 := by
  rw [scanRoot,ite_eq_left (show s.next+1 ≤ m from h)]
  dsimp only
  split <;> rfl

end Scan

variable [NeZero m] {s : Scan m} {e : Cables m d} {L : Pending m d}
    {heads : Heads m d} {n : Next d} {i : Fin d} {l : List (Fin d)}

/-- In addition to the queue invariant, each graph edge is either
accounted for by its stored labels or still in an unconsumed list. -/
structure Tracked (e : Cables m d) (n : Next d) (heads : Heads m d)
    (L : Pending m d) (s : Scan m) : Prop where
  state : Scan.State (edge e) s
  chain : ∀ u, Chain n (heads u) (L u)
  actual : ∀ u i, i ∈ L u → edge e u (e i).2.2
  cover : ∀ u v, edge e u v → s.Good u v ∨ ∃ i ∈ L u, (e i).2.2 = v
  retired : ∀ j < s.front, L (s.get j) = []

theorem Tracked.begin (hw : Wired e (List.finRange d) (heads,n) L) :
    Tracked e n heads L (Scan.start m) := by
  refine ⟨Scan.state_start ..,hw.chain,?_,?_,by simp [Scan.start]⟩
  · intro u i hi
    obtain ⟨_,h₁,h₂⟩ := (hw.slots u i).mp hi
    exact ⟨i, by rw [← h₂,← h₁]⟩
  · rintro u v ⟨i,hi⟩
    exact .inr ⟨i,(hw.slots u i).mpr ⟨List.mem_finRange _,by simp [hi]⟩,by simp [hi]⟩

theorem Tracked.closed (h : Tracked e n heads L s) : Scan.Closed (edge e) s := by
  intro j hj v he
  refine (h.cover _ _ he).resolve_right ?_
  simp [h.retired j hj]

theorem Tracked.scanRoot (h : Tracked e n heads L s) (ht : s.front = s.back) :
    Tracked e n heads L s.scanRoot := by
  obtain ⟨hs,hg⟩ := h.state.scanRoot ht
  refine ⟨hs,h.chain,h.actual,fun u v he =>
    (h.cover u v he).imp_left (fun h => h.grow hg),?_⟩
  intro j hj
  rw [Scan.front_scanRoot] at hj
  rw [Scan.get_scanRoot h.state.queue (hj.trans_le h.state.queue.order)]
  exact h.retired j hj

theorem Tracked.retire (h : Tracked e n heads L s) (ht : s.front < s.back)
    (hp : (heads s.top).1 = false) : Tracked e n heads L s.retire := by
  refine ⟨⟨h.state.queue.retire ht,h.state.law.retire,h.state.layer.retire⟩,
    h.chain,h.actual,fun u v he =>
      (h.cover u v he).imp_left (fun h => h.grow (Scan.Grows.of_label fun _ _ => rfl)),?_⟩
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hl
  · exact (h.chain s.top).off hp
  · exact h.retired j hl

theorem Tracked.visit (h : Tracked e n heads L s) (ht : s.front < s.back)
    (hs : ∀ u v, edge e u v → edge e v u)
    (he : L s.top = i :: l) (hn : Chain n (n i) l) :
    Tracked e n (Function.update heads s.top (n i)) (Function.update L s.top l)
      (s.visit (e i).2.2) := by
  have haj := h.actual s.top i (by simp [he])
  obtain ⟨hst,hg,hgood⟩ := h.state.visit h.closed ht haj (hs _ _ haj)
  refine ⟨hst,?_,?_,?_,?_⟩
  · intro u
    by_cases hu : u = s.top
    · rw [hu,Function.update_self,Function.update_self]
      exact hn
    · rw [Function.update_of_ne hu,Function.update_of_ne hu]
      exact h.chain u
  · intro u j hj
    apply h.actual
    by_cases hu : u = s.top
    · rw [hu,Function.update_self] at hj
      rw [hu,he]
      exact List.mem_cons_of_mem _ hj
    · rwa [Function.update_of_ne hu] at hj
  · intro u v huv
    rcases h.cover u v huv with h'|⟨j,hj,rfl⟩
    · exact .inl (h'.grow hg)
    by_cases hu : u = s.top
    · subst u
      rw [he,List.mem_cons] at hj
      rcases hj with rfl|hj
      · exact .inl hgood
      · exact .inr ⟨_,by rw [Function.update_self]; exact hj,rfl⟩
    · exact .inr ⟨j,by rw [Function.update_of_ne hu]; exact hj,rfl⟩
  · intro j hj
    rw [Scan.front_visit] at hj
    have hj' := hj.trans ht
    have hne : s.get j ≠ s.top :=
      fun he => hj.ne (h.state.queue.unique j hj' _ ht he)
    rw [Scan.get_visit h.state.queue _ hj',Function.update_of_ne hne]
    exact h.retired j hj


end Rank2.Forest.Bfs
