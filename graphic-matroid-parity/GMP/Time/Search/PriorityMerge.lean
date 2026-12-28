import GMP.Time.Search.Steep

/-!
# Computing the batch by merging two already ordered stacks

This proof uses only comparisons of the predecessor ranks before the
pivot. The retiree wins the only possible tie. No flags for equal runs
and no stable sorting algorithm are needed.
-/

namespace GMP.Search.Climb

open UMP.HI GMP.Graphic

variable {V F : Type} {s w : State V F} {x y z u v : V} {p q : List V} {f : Fork V}
  {c : Config V}

def priority (c : Config V) (w : State V F) (a b : V) :=
  decide (key c w b < key c w a) ||
    (key c w a == key c w b && (w.retired a || !w.retired b))

def earlier (c : Config V) (s : State V F) (a b : V) := decide (key c s b ≤ key c s a)

theorem priority_trans (c : Config V) (w : State V F) :
    ∀ x y z, priority c w x y = true → priority c w y z = true → priority c w x z = true := by
  intro x y z
  cases hx : w.retired x <;> cases hy : w.retired y <;> cases hz : w.retired z <;>
    simp [priority,hx,hy,hz] <;> omega

theorem priority_total (c : Config V) (w : State V F) :
    ∀ x y, (priority c w x y || priority c w y x) = true := by
  intro x y
  cases hx : w.retired x <;> cases hy : w.retired y <;> simp [priority,hx,hy] <;> omega

theorem priority_same (a : priority c w x y = true) (b : priority c w y x = true) :
    key c w x = key c w y ∧ w.retired x = w.retired y := by
  cases hx : w.retired x <;> cases hy : w.retired y <;>
    simp [priority,hx,hy] at * <;> omega

theorem merge_congr {a b : V → V → Bool} (e : ∀ x ∈ p, ∀ y ∈ q, a x y = b x y) :
    p.merge q a = p.merge q b := by
  induction p,q using List.merge.induct a with
  | case1 => simp
  | case2 => simp
  | case3 z p v q h ih =>
    have hz := e _ List.mem_cons_self _ List.mem_cons_self
    have i := ih (fun x hx => e x (List.mem_cons_of_mem _ hx))
    rw [List.merge,List.merge,hz,ite_eq_left (hz ▸ h),ite_eq_left (hz ▸ h),i]
  | case4 z p v q h ih =>
    have hz := e _ List.mem_cons_self _ List.mem_cons_self
    have i := ih (fun x hx y hy => e x hx y (List.mem_cons_of_mem _ hy))
    rw [List.merge,List.merge,hz,ite_eq_right (hz ▸ h),ite_eq_right (hz ▸ h),i]

structure Ranking (c : Config V) (s w : State V F) (f : Fork V) : Prop where
  active : ∀ z ∈ f.arms, w.labeled z = s.labeled z
  high : (pending s f.high).Pairwise fun z v => key c s v < key c s z
  low : (pending s f.low).Pairwise fun z v => key c s v < key c s z
  order : ∀ z, Config.arrivals s f z → ∀ v, Config.arrivals s f v →
    (key c w z ≤ key c w v ↔ key c s z ≤ key c s v)
  tie : ∀ z ∈ pending s f.high, ∀ v ∈ pending s f.low,
    key c s z = key c s v → w.retired z = true ∧ w.retired v = false

def batch (c : Config V) (s : State V F) (f : Fork V) : List V :=
  (pending s f.high).merge (pending s f.low) (earlier c s)

theorem mem_batch : z ∈ batch c s f ↔ Config.arrivals s f z := by
  simp [batch,List.mem_merge,Config.arrivals,Fork.arms,or_and_right]

theorem Meet.distinct (h : Meet s x y f) (c : Config V) : (batch c s f).Nodup :=
  (List.merge_perm_append _).nodup_iff.mpr
    (List.nodup_append.mpr ⟨h.high_set,h.low_set,fun _ a _ b e => h.apart a (e.symm ▸ b)⟩)

theorem batch_length (c : Config V) (s : State V F) (f : Fork V) :
    (batch c s f).length = steps s f.high + steps s f.low :=
  (List.merge_perm_append _).length_eq.trans List.length_append

theorem high_arr (h : z ∈ pending s f.high) : Config.arrivals s f z :=
  ⟨List.mem_append_left _ (mem_pending.mp h).1,(mem_pending.mp h).2⟩

theorem low_arr (h : z ∈ pending s f.low) : Config.arrivals s f z :=
  ⟨List.mem_append_right _ (mem_pending.mp h).1,(mem_pending.mp h).2⟩

theorem same_side {r : V → ℕ} (a : p.Pairwise fun z v => r v < r z)
    (hz : z ∈ p) (hv : v ∈ p) (e : r z = r v) : z = v := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((List.pairwise_iff_getElem.mp a i j hi hj lt).ne e.symm).elim
  · subst j; rfl
  · exact ((List.pairwise_iff_getElem.mp a j i hj hi gt).ne e).elim

namespace Ranking

variable (a : Ranking c s w f)
include a

theorem strict (hz : Config.arrivals s f z) (hv : Config.arrivals s f v) :
    key c w z < key c w v ↔ key c s z < key c s v :=
  not_le.symm.trans ((not_congr (a.order v hv z hz)).trans not_le)

theorem equiv (hz : Config.arrivals s f z) (hv : Config.arrivals s f v) :
    key c w z = key c w v ↔ key c s z = key c s v := by
  rw [le_antisymm_iff,le_antisymm_iff,a.order _ hz _ hv,a.order _ hv _ hz]

theorem unique (hz : Config.arrivals s f z) (hv : Config.arrivals s f v)
    (b : priority c w z v = true) (d : priority c w v z = true) : z = v := by
  obtain ⟨eq,same⟩ := priority_same b d
  have lk := (a.equiv hz hv).mp eq
  rw [← mem_batch (c := c),batch,List.mem_merge] at hz hv
  rcases hz with h|h <;> rcases hv with g|g
  · exact same_side a.high h g lk
  · obtain ⟨l,r⟩ := a.tie _ h _ g lk
    rw [l,r] at same
    contradiction
  · obtain ⟨l,r⟩ := a.tie _ g _ h lk.symm
    rw [l,r] at same
    contradiction
  · exact same_side a.low h g lk

theorem sorted : (batch c s f).Pairwise fun z v => priority c w z v = true := by
  have matchKey : ∀ z ∈ pending s f.high, ∀ v ∈ pending s f.low,
      earlier c s z v = priority c w z v := by
    intro z hz v hv
    have hl := high_arr hz
    have hr := low_arr hv
    apply Bool.eq_iff_iff.mpr
    simp only [earlier,priority,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,a.strict hr hl,a.equiv hl hr]
    by_cases eq : key c s z = key c s v
    · simp [(a.tie _ hz _ hv eq).1,eq]
    omega
  rw [batch,merge_congr matchKey]
  apply List.pairwise_merge (priority_trans c w) (priority_total c w)
  · apply a.high.imp_of_mem
    intro z v hz hv lt
    simp [priority,(a.strict (high_arr hv) (high_arr hz)).mpr lt]
  · apply a.low.imp_of_mem
    intro z v hz hv lt
    simp [priority,(a.strict (low_arr hv) (low_arr hz)).mpr lt]

variable [DecidableEq V]

theorem membership : z ∈ w.batch c f ↔ Config.arrivals s f z := by
  rw [State.batch_mem]
  exact and_congr_right fun h => by rw [a.active _ h]

theorem batch_eq (t : Meet s x y f) : batch c s f = w.batch c f := by
  refine List.Perm.eq_of_pairwise (le := fun z v => priority c w z v = true)
    (fun _ _ hz hv => a.unique (mem_batch.mp hz) (a.membership.mp hv)) a.sorted
    (List.pairwise_mergeSort (priority_trans c w) (priority_total c w) _) ?_
  exact (List.perm_ext_iff_of_nodup (t.distinct c) State.batch_nodup).mpr
    (fun _ => mem_batch.trans a.membership.symm)

end Ranking
end GMP.Search.Climb
