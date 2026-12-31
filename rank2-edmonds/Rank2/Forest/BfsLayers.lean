import Rank2.Forest.BfsLabels

/-! Monotonicity of the pending queue. During one component sweep all
pending vertices have the current root. No seen vertex with this root
can be more than one level beyond the front of the queue. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Scan
variable [NeZero m] {s : Scan m} {v : Fin m} {E : Fin m → Fin m → Prop}

structure Layer (s : Scan m) : Prop where
  same : ∀ i, s.front ≤ i → i < s.back →
    (s.label (s.get i)).root = (s.label s.top).root
  sorted : ∀ i, s.front ≤ i → ∀ j, i ≤ j → j < s.back →
    (s.label (s.get i)).depth ≤ (s.label (s.get j)).depth
  cap : s.front < s.back → ∀ v, (s.label v).seen = true →
    (s.label v).root = (s.label s.top).root →
    (s.label v).depth ≤ (s.label s.top).depth + 1

theorem Layer.retire (h : s.Layer) : s.retire.Layer := by
  refine ⟨?_,fun i hi j hij hj =>
    h.sorted i (Nat.le_of_succ_le hi) j hij hj,?_⟩
  · intro i hi hi'
    exact (h.same i (Nat.le_of_succ_le hi) hi').trans
      (h.same _ (Nat.le_succ _) (lt_of_le_of_lt hi hi')).symm
  · intro ht a ha he
    have ht' : s.front + 1 < s.back := ht
    have hx := h.same _ (Nat.le_succ _) ht'
    exact (h.cap (Nat.lt_of_succ_lt ht') a ha (he.trans hx)).trans
      (Nat.succ_le_succ (h.sorted _ le_rfl _ (Nat.le_succ _) ht'))

theorem Layer.change (h : s.Layer) (v u : Fin m) : (s.change v u).Layer := by
  refine ⟨fun i hi hi' => ?_,fun i hi j hij hj => ?_,?_⟩
  · rw [change_root,change_root]
    exact h.same i hi hi'
  · rw [change_depth,change_depth]
    exact h.sorted i hi j hij hj
  · intro ht a ha he
    rw [change_seen] at ha
    rw [change_root,change_root] at he
    rw [change_depth,change_depth]
    exact h.cap ht a ha he

theorem layer_empty (he : s.front = s.back) : s.Layer := by
  refine ⟨?_,?_,?_⟩
  · intro i hi hi'
    omega
  · intro i hi j hij hj
    omega
  · intro ht
    omega

theorem layer_seed (he : s.front = s.back) (hs : Legal E s)
    (hn : v.val = s.next) : (s.seed v).Layer := by
  have unique : ∀ i, (s.seed v).front ≤ i → i < (s.seed v).back → i = s.front := by
    intro i hi hi'
    change s.front ≤ i at hi
    change i < s.back + 1 at hi'
    omega
  refine ⟨?_,?_,?_⟩
  · intro i hi hi'
    rw [unique _ hi hi']
    exact rfl
  · intro i hi j hij hj
    rw [unique _ hi (hij.trans_lt hj),unique _ (hi.trans hij) hj]
  · intro ht a ha ea
    have et : (s.seed v).top = v := by
      change (s.add v v v 0).get s.front = _
      rw [he,get_back]
    rw [et] at ea ⊢
    by_cases e : a = v
    · rw [e]
      exact Nat.le_succ _
    have hn' : (s.seed v).label a = s.label a := label_add_ne e _ _ _ _
    rw [hn'] at ha ea
    have he' : (s.label a).root = v := ea.trans (congrArg Ticket.root
      (show (s.seed v).label v = ⟨true,v,v,0⟩ from label_add ..))
    have ho := (hs.valid a ha).early
    rw [he',hn] at ho
    exact (Nat.lt_irrefl _ ho).elim

theorem Layer.discover (h : s.Layer) (q : s.Queue) (ht : s.front < s.back)
    (hv : (s.label v).seen = false) : (s.discover v).Layer := by
  have hb := q.room hv
  have eq : ∀ i < s.back, (s.discover v).label ((s.discover v).get i) = s.label (s.get i) := by
    intro i hi
    rw [Scan.discover,get_before hb hi,label_add_ne (q.fresh hv hi)]
  have et : (s.discover v).label (s.discover v).top = s.label s.top := eq _ ht
  have ev : (s.discover v).label ((s.discover v).get s.back) =
      ⟨true,(s.label s.top).root,s.top,(s.label s.top).depth+1⟩ := by
    rw [Scan.discover,get_back,label_add]
  refine ⟨?_,?_,?_⟩
  · intro i hi hi'
    rw [et]
    rcases (Nat.lt_succ_iff.mp hi').eq_or_lt with rfl|hi'
    · rw [ev]
    · rw [eq _ hi']
      exact h.same _ hi hi'
  · intro i hi j hij hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hj
    · rcases hij.eq_or_lt with rfl|hi'
      · exact le_rfl
      rw [eq _ hi',ev]
      exact h.cap ht _ (q.listed i hi') (h.same i hi hi')
    · rw [eq i (hij.trans_lt hj),eq _ hj]
      exact h.sorted i hi j hij hj
  · intro _ a ha he
    rw [et] at he ⊢
    by_cases e : a = v
    · rw [e,Scan.discover,label_add]
    have hn : (s.discover v).label a = s.label a := label_add_ne e _ _ _ _
    rw [hn] at ha he ⊢
    exact h.cap ht a ha he

structure State (E : Fin m → Fin m → Prop) (s : Scan m) : Prop where
  queue : s.Queue
  law : Legal E s
  layer : s.Layer

theorem state_start (m : ℕ) [NeZero m] (E : Fin m → Fin m → Prop) :
    State E (start m) := by
  refine ⟨?_,?_,layer_empty rfl⟩
  · constructor <;> simp [start]
  · constructor <;> simp [start]

theorem State.scanRoot (h : State E s) (he : s.front = s.back) :
    State E s.scanRoot ∧ s.Grows s.scanRoot := by
  unfold Scan.scanRoot
  by_cases hn : s.next+1 ≤ m
  · rw [ite_eq_left hn]
    let v : Fin m := slot s.next
    have hs : v.val = s.next := val_slot hn
    change State E (if (s.label v).seen then s.advance else s.seed v) ∧
      s.Grows (if (s.label v).seen then s.advance else s.seed v)
    cases hv : (s.label v).seen with
    | true =>
      exact ⟨⟨h.queue.advance,h.law.advance hn hs hv,layer_empty he⟩,
        Grows.of_label fun _ _ => rfl⟩
    | false =>
      refine ⟨⟨(h.queue.add hv _ _ _).advance,h.law.seed hv hs,
        layer_seed he h.law hs⟩,Grows.of_label ?_⟩
      intro a ha
      have ha' : a ≠ v := fun e => by subst a; rw [hv] at ha; contradiction
      exact label_add_ne ha' s v v 0
  · rw [ite_eq_right hn]
    exact ⟨h,Grows.of_label fun _ _ => rfl⟩

def Closed (E : Fin m → Fin m → Prop) (s : Scan m) :=
  ∀ i < s.front, ∀ v, E (s.get i) v → s.Good (s.get i) v

theorem State.agree (h : State E s) (hc : Closed E s)
    (hv : (s.label v).seen = true) (he : E v s.top) :
    (s.label v).root = (s.label s.top).root := by
  obtain ⟨i,hi,rfl⟩ := h.queue.complete _ hv
  rcases lt_or_ge i s.front with hi'|hi'
  · exact (hc _ hi' _ he).root
  · exact h.layer.same _ hi' hi

end Scan

end Rank2.Forest.Bfs
