import Rank2.Forest.BfsVisit

/-! A bounded pass over the vertices, a bounded pass over the queue,
and one step for each nonempty adjacency cell. The fixed step count
also bounds executions on malformed input; symmetry is needed only for
the graph-theoretic conclusions. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

abbrev Config (m d : ℕ) := Heads m d × Scan m

variable [NeZero m] {e : Cables m d} {n : Next d} {L : Pending m d}
    {z : Config m d}

def step (e : Cables m d) (n : Next d) (z : Config m d) : Config m d :=
  let s := z.2
  let heads := z.1
  if s.back ≤ s.front then (heads,s.scanRoot)
  else
    let p := heads s.top
    if p.1 then
      (Function.update heads s.top (n p.2),s.visit (e p.2).2.2)
    else (heads,s.retire)

def steps (m d : ℕ) := m+m+d

def sweep [NeZero d] (e : Cables m d) : Scan m :=
  let a := lists e
  (((step e a.2)^[steps m d]) (a.1,Scan.start m)).2

def budget (L : Pending m d) (s : Scan m) := (m-s.next) + (m-s.front) + remaining L

theorem step_bound (hs : ∀ u v, edge e u v → edge e v u)
    (h : Tracked e n z.1 L z.2) :
    ∃ L', Tracked e n (step e n z).1 L' (step e n z).2 ∧
      budget L' (step e n z).2 ≤ budget L z.2 - 1 := by
  rcases z with ⟨heads,s⟩
  change Tracked e n heads L s at h
  unfold step
  dsimp only
  by_cases hq : s.back ≤ s.front
  · rw [ite_eq_left hq]
    have he := le_antisymm h.state.queue.order hq
    refine ⟨L,h.scanRoot he,?_⟩
    by_cases hr : s.next < m
    · change budget L s.scanRoot ≤ budget L s - 1
      rw [budget,budget,Scan.front_scanRoot,Scan.next_scanRoot hr]
      omega
    have hh : s.next = m := le_antisymm h.state.law.limit (le_of_not_gt hr)
    have hall : ∀ v, (s.label v).seen = true :=
      fun v => h.state.law.marked _ (by rw [hh]; exact v.isLt)
    have hf : s.back = m := by
      by_contra hn
      have hl := lt_of_le_of_ne h.state.queue.limit hn
      have hs' : Function.Surjective s.queue := by
        intro v
        obtain ⟨i,_,hi⟩ := h.state.queue.complete v (hall v)
        exact ⟨_,hi⟩
      have hinj := Finite.injective_iff_surjective.mpr hs'
      obtain ⟨i,hi,hv⟩ := h.state.queue.complete _ (hall (s.get s.back))
      have hev := congrArg Fin.val (hinj hv)
      rw [Scan.val_slot (hi.trans hl),Scan.val_slot hl] at hev
      exact hi.ne hev
    have hl : remaining L = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      obtain ⟨i,hi,rfl⟩ := h.state.queue.complete _ (hall v)
      rw [h.retired i (hi.trans_le hq)]
      rfl
    change budget L s.scanRoot ≤ budget L s - 1
    have hn : s.scanRoot = s := by
      rw [Scan.scanRoot,ite_eq_right (show ¬s.next+1 ≤ m from hr)]
    simp [hn,budget,hl,hh,he,hf]
  rw [ite_eq_right hq]
  have ht := lt_of_not_ge hq
  by_cases hp : (heads s.top).1 = true
  · rw [ite_eq_left hp]
    obtain ⟨l,he,hn⟩ := (h.chain _).pop hp
    refine ⟨_,h.visit ht hs he hn,?_⟩
    let L' := Function.update L s.top l
    have hr : remaining L = remaining L' + 1 := by
      rw [← remaining_cons L' s.top (heads s.top).2]
      have hl : L' s.top = l := Function.update_self ..
      rw [hl,← he]
      simp [L']
    change budget L' (s.visit _) ≤ budget L s - 1
    rw [budget,budget,Scan.next_visit,Scan.front_visit,hr]
    omega
  · rw [ite_eq_right hp]
    refine ⟨L,h.retire ht (Bool.eq_false_iff.mpr hp),?_⟩
    change budget L s.retire ≤ budget L s - 1
    have hl := ht.trans_le h.state.queue.limit
    simp only [budget,Scan.retire]
    omega

theorem pass_bound (hs : ∀ u v, edge e u v → edge e v u) (k : ℕ)
    (h : Tracked e n z.1 L z.2) :
    ∃ L', Tracked e n (((step e n)^[k]) z).1 L' (((step e n)^[k]) z).2 ∧
      budget L' (((step e n)^[k]) z).2 ≤ budget L z.2 - k := by
  induction k with
  | zero => exact ⟨L,h,le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨L',h',h₁⟩ := ih
    obtain ⟨L'',h'',h₂⟩ := step_bound hs h'
    exact ⟨L'',h'',by omega⟩

structure Complete (e : Cables m d) (s : Scan m) : Prop where
  valid : ∀ v, Scan.Record (edge e) s v
  good : ∀ u v, edge e u v → s.Good u v

theorem complete [NeZero d] (e : Cables m d)
    (hs : ∀ u v, edge e u v → edge e v u) : Complete e (sweep e) := by
  obtain ⟨L,hl⟩ := wiring e
  let z : Config m d := ((lists e).1,Scan.start m)
  have ht : Tracked e (lists e).2 z.1 L z.2 := Tracked.begin hl
  have hb : budget L z.2 ≤ steps m d := by
    have hl' : remaining L ≤ d := by simpa using hl.bound
    simp [budget,z,Scan.start,steps,hl']
  obtain ⟨L',h,hb'⟩ := pass_bound hs (steps m d) ht
  rw [Nat.sub_eq_zero_of_le hb] at hb'
  have he : budget L' (sweep e) = 0 := Nat.eq_zero_of_le_zero hb'
  change Tracked e _ _ _ (sweep e) at h
  unfold budget at he
  have hall : ∀ v, ((sweep e).label v).seen = true :=
    fun v => h.state.law.marked _ (v.isLt.trans_le (by omega))
  refine ⟨fun v => h.state.law.valid v (hall v),?_⟩
  intro u v huv
  obtain ⟨i,hi,rfl⟩ := h.state.queue.complete u (hall u)
  exact h.closed i (hi.trans_le (h.state.queue.limit.trans (by omega))) v huv

end Rank2.Forest.Bfs
