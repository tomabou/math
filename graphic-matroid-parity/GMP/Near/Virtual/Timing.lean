import GMP.Near.Virtual.Sorted
import GMP.Near.Virtual.Ancestry

/-!
# Correct nesting of the event order

The prefix of length i contains exactly those events at positions
strictly less than i. A retained node is open if it has entered, and
has yet to leave, at this prefix.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample GMP.Near.Radix GMP.Cluster.Inorder

structure Sweep (s : Store) (a q : Tape) (R N K H : ℕ) (b : Array ℕ) : Prop where
  reg : Registry s R N K H a
  fit : Sample.Fits R K q
  sorted : Schedule s a q R H b

def Open (a : Tape) (b : Array ℕ) (i u : ℕ) :=
  Live a u ∧ position b (enter u) < i ∧ i ≤ position b (leave u)

variable {s : Store} {a q : Tape} {b : Array ℕ} {R N K H u v w i j e : ℕ}

theorem Sweep.increasing (h : Sweep s a q R N K H b) (hu : Live a u) :
    position b (enter u) < position b (leave u) := by
  apply h.sorted.earlier (enter_lt hu q) (leave_lt hu q)
  rw [stamp_enter s q R H hu,stamp_leave s q R H hu]
  obtain ⟨_,lt,_⟩ := h.reg.tree.range _ (h.reg.valid hu).2
  simp only [Before,beginKey,endKey]
  omega

theorem Sweep.nested (h : Sweep s a q R N K H b) (hu : Live a u) (hv : Live a v)
    (up : Strict s a u v) :
    position b (enter u) < position b (enter v) ∧
    position b (leave v) < position b (leave u) := by
  have lt := up.deeper h.reg hu hv
  have le := h.reg.tree.height _ (h.reg.valid hv).2
  obtain ⟨eq,l,r⟩ := up.1
  constructor
  · apply h.sorted.earlier (enter_lt hu q) (enter_lt hv q)
    rw [stamp_enter s q R H hu,stamp_enter s q R H hv]
    simp only [Before,beginKey]
    omega
  apply h.sorted.earlier (leave_lt hv q) (leave_lt hu q)
  rw [stamp_leave s q R H hu,stamp_leave s q R H hv]
  simp only [Before,endKey]
  omega

theorem Sweep.disjoint (h : Sweep s a q R N K H b) (hu : Live a u) (hv : Live a v)
    (lt : owner a u < owner a v ∨ owner a u = owner a v ∧
       (node s (idAt a u)).past ≤ (node s (idAt a v)).first) :
    position b (leave u) < position b (enter v) := by
  apply h.sorted.earlier (leave_lt hu q) (enter_lt hv q)
  rw [stamp_leave s q R H hu,stamp_enter s q R H hv]
  simp only [Before,beginKey,endKey]
  omega

theorem Sweep.cross (h : Sweep s a q R N K H b) (hu : Live a u) (hv : Live a v)
    (l : position b (enter u) < position b (leave v))
    (r : position b (enter v) < position b (leave u)) :
    u = v ∨ Strict s a u v ∨ Strict s a v u := by
  have same : owner a u = owner a v := by
    rcases lt_trichotomy (owner a u) (owner a v) with lt|eq|gt
    · exact (r.not_ge (h.disjoint hu hv (.inl lt)).le).elim
    · exact eq
    exact (l.not_ge (h.disjoint hv hu (.inl gt)).le).elim
  rcases compare h.reg hu hv same with eq|x|x|x|x
  · exact .inl eq
  · exact .inr (.inl x)
  · exact .inr (.inr x)
  · exact (r.not_ge (h.disjoint hu hv (.inr ⟨same,x⟩)).le).elim
  exact (l.not_ge (h.disjoint hv hu (.inr ⟨same.symm,x⟩)).le).elim

theorem Sweep.enter_open (h : Sweep s a q R N K H b) (hv : Live a v) :
    Open a b (position b (enter v)) u ↔ Live a u ∧ Strict s a u v := by
  constructor
  · rintro ⟨hu,l,r⟩
    have lt := l.trans (h.increasing hv)
    have neq : enter v ≠ leave u := by unfold enter leave; omega
    have lt' : position b (enter v) < position b (leave u) := by
      refine r.lt_of_ne (fun eq => neq ?_)
      rw [← h.sorted.get_pos (enter_lt hv q),eq,h.sorted.get_pos (leave_lt hu q)]
    refine ⟨hu,?_⟩
    rcases h.cross hu hv lt lt' with eq|up|down
    · exact (l.ne (congrArg (fun w => position b (enter w)) eq)).elim
    · exact up
    exact (l.not_ge (h.nested hv hu down).1.le).elim
  rintro ⟨hu,up⟩
  obtain ⟨l,r⟩ := h.nested hu hv up
  exact ⟨hu,l,((h.increasing hv).trans r).le⟩

theorem Sweep.leave_open (h : Sweep s a q R N K H b) (hv : Live a v) :
    Open a b (position b (leave v)) u ↔ Live a u ∧ Above s a u v := by
  constructor
  · rintro ⟨hu,l,r⟩
    refine ⟨hu,?_⟩
    rcases h.cross hu hv l ((h.increasing hv).trans_le r) with eq|up|down
    · exact eq ▸ Above.refl ..
    · exact up.1
    exact ((h.nested hv hu down).2.not_ge r).elim
  rintro ⟨hu,up⟩
  by_cases eq : u = v
  · subst u
    exact ⟨hu,h.increasing hu,le_rfl⟩
  obtain ⟨l,r⟩ := h.nested hu hv ⟨up,eq⟩
  exact ⟨hu,l.trans (h.increasing hv),r.le⟩

theorem Sweep.probe_open (h : Sweep s a q R N K H b) (hj : j < q.size) :
    Open a b (position b (probe a j)) u ↔
      Encloses s a (item q j).1 (item q j).2 u := by
  constructor
  · rintro ⟨hu,l,r⟩
    have p := h.sorted.before (enter_lt hu q) (probe_lt a hj) l.le
    have t := h.sorted.before (probe_lt a hj) (leave_lt hu q) r
    rw [stamp_enter s q R H hu,stamp_probe] at p
    rw [stamp_leave s q R H hu,stamp_probe] at t
    refine ⟨hu,?_⟩
    simp only [Before,beginKey,endKey,probeKey,Zone] at p t ⊢
    omega
  rintro ⟨hu,same,l,r⟩
  obtain ⟨lo,lt,_⟩ := h.reg.tree.range _ (h.reg.valid hu).2
  refine ⟨hu,?_,?_⟩
  · apply h.sorted.earlier (enter_lt hu q) (probe_lt a hj)
    rw [stamp_enter s q R H hu,stamp_probe]
    simp only [Before,beginKey,probeKey]
    omega
  apply le_of_lt
  apply h.sorted.earlier (probe_lt a hj) (leave_lt hu q)
  rw [stamp_leave s q R H hu,stamp_probe]
  simp only [Before,endKey,probeKey]
  omega

end GMP.Near.Virtual
