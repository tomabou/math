import GMP.Time.Search.Climb

/-!
# The first common block by simultaneous jumps

Visit one predecessor on each side per iteration, storing the first
index of every block visited. Once a side reaches the root it can
repeat the root. A shorter arm may visit ancestors above the joint.
It cannot meet the other arm there prematurely, since every strict
arm entrance is absent from the entire opposite path.
-/

namespace GMP.Search.Climb

open UMP.HI UMP.HI.Config GMP.Graphic

variable {V F : Type} {s : State V F} {x y z u : V} {f : Fork V} {c : Config V}
  {a b p : List V} {k i j : ℕ}

structure Meet (s : State V F) (x y : V) (f : Fork V) : Prop where
  left : Route s f.left x (pending s f.high)
  right : Route s f.right y (pending s f.low)
  joint : s.block f.left = s.block f.right
  high : ∀ i, i < steps s f.high → ∀ j, name s x i ≠ name s y j
  low : ∀ j, j < steps s f.low → ∀ i, name s x i ≠ name s y j
  high_set : (pending s f.high).Nodup
  low_set : (pending s f.low).Nodup
  apart : List.Disjoint (pending s f.high) (pending s f.low)

namespace Meet

variable (h : Meet s x y f)

def time (s : State V F) (f : Fork V) := max (steps s f.high) (steps s f.low)

include h

theorem equal : name s x (steps s f.high) = name s y (steps s f.low) := by
  rw [name,name,steps,steps,h.left.last,h.right.last,h.joint]

theorem first (eq : name s x i = name s y j) :
    steps s f.high ≤ i ∧ steps s f.low ≤ j :=
  ⟨le_of_not_gt (fun h' => h.high _ h' j eq),le_of_not_gt (fun h' => h.low _ h' i eq)⟩

theorem too_soon (hi : i < time s f) (hj : j < time s f) :
    name s x i ≠ name s y j := by
  intro eq
  obtain ⟨a,b⟩ := h.first eq
  unfold time at hi hj
  omega

theorem bounded [Fintype V] :
    steps s f.high + steps s f.low ≤ Fintype.card V := by
  classical
  have nd := List.nodup_append.mpr ⟨h.high_set,h.low_set,fun _ ha _ hb eq => h.apart ha (eq.symm ▸ hb)⟩
  have bound := Finset.card_le_univ (pending s f.high ++ pending s f.low).toFinset
  rw [List.toFinset_card_of_nodup nd,List.length_append] at bound
  exact bound

theorem time_lt [Fintype V] : time s f < Fintype.card V + 1 := by
  have := h.bounded
  unfold time
  omega

end Meet

theorem last_of_end (tail : ∃ l, a ++ u :: b = l ++ [x]) :
    (u :: b).getLast? = some x := by
  have h := List.getLast?_eq_some_iff.mpr tail
  rw [List.getLast?_append,List.getLast?_eq_some_getLast (show u::b ≠ [] by simp)] at h
  exact (List.getLast?_eq_some_getLast (show u::b ≠ [] by simp)).trans h

theorem endpoint (a : Walks s) (lx : s.labeled x = true) : x ∈ s.path x := by
  obtain ⟨b,e⟩ := a.ends x lx
  simp [e]

theorem of_fork [DecidableEq V] (forest : Forest s) (orig : Origins s)
    (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f)
    (known : ∀ z ∈ f.arms, s.known z = true) : Meet s x y f := by
  have px := forest.simple x lx
  have py := forest.simple y ly
  have wx := forest.walks.path _ lx
  have wy := forest.walks.path _ ly
  have xx := endpoint forest.walks lx
  have yy := endpoint forest.walks ly
  have ex := forest.walks.ends _ lx
  have ey := forest.walks.ends _ ly
  have top := high_apart found px
  have bot := forest.walks.apart forest.simple lx ly found
  obtain ⟨eq,⟨a,h,px',_⟩,⟨b,l,py',_⟩,hi,lo⟩ := s.fork_spec found
  have nh : ∀ z ∈ f.arms, s.block z ≠ s.block f.left :=
    fun _ hz e => fork_misses found px py e hz
  have ndx := px
  have ndy := py
  rw [px'] at ndx hi ex
  rw [py'] at ndy lo ey
  rw [suffix_of_simple ndx] at hi
  rw [suffix_of_simple ndy] at lo
  have left : Route s f.left x (pending s f.high) := by
    apply compress (a := a) forest orig
    · rw [hi,← px']; exact wx
    · rw [hi]; exact ndx
    · exact fun z hz => known z (List.mem_append_left _ hz)
    · exact fun z hz => nh z (List.mem_append_left _ hz)
    · rw [hi]; exact last_of_end ex
  have right : Route s f.right y (pending s f.low) := by
    apply compress (a := b) forest orig
    · rw [lo,← py']; exact wy
    · rw [lo]; exact ndy
    · exact fun z hz => known z (List.mem_append_right _ hz)
    · rw [← eq]
      exact fun z hz => nh z (List.mem_append_right _ hz)
    · rw [lo]; exact last_of_end ey
  refine ⟨left,right,eq,?_,?_,?_,?_,?_⟩
  · intro i h j e
    have miss := top _ (mem_pending.mp (left.member h)).1
    exact miss (e.symm ▸ name_mem wy yy j)
  · intro j h i e
    have miss := bot _ (mem_pending.mp (right.member h)).1
    exact miss (e ▸ name_mem wx xx i)
  · rw [hi,pending]
    exact List.nodup_reverse.mpr (((List.nodup_cons.mp (List.nodup_append.mp ndx).2.1).2).filter _)
  · rw [lo,pending]
    exact List.nodup_reverse.mpr (((List.nodup_cons.mp (List.nodup_append.mp ndy).2.1).2).filter _)
  · intro z hz hy
    apply top z (mem_pending.mp hz).1
    rw [py',← lo]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_pending.mp hy).1)

theorem of_scan [DecidableEq V] [Fintype V] {s : State V Bit}
    (bank : c.Bank) (scan : c.MergeScan s k x y) (found : s.fork x y = some f) :
    Meet s x y f := by
  have route := (scan.found bank found).1
  have cur := scan.step.ready.good
  have core := bank.beforeChart.core _ cur
  obtain ⟨_,_,_,_,_,_,_,_,high,low,_⟩ := scan
  exact of_fork cur.2.2.1 cur.2.2.2 (core.ord.slots _ _ _ high).1
    (core.ord.slots _ _ _ low).1 found (fun z h => route.known z (f.contains _ h))

end GMP.Search.Climb

