import Rank2.UniformForest.Install
import Rank2.Forest.Ancestry

/-! Recover the current and next component of any old node in
constant time. The old root remains in the component after every
contraction, so no chain of previous owner maps need be traversed. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Forest.Bfs
variable {J : Journal Y} {P : Draft J} {z : P.Report} {a : Fin m → Fin 2}
    {d : Sheet m} {r : P.Nodes} {v : Fin m}

variable {O : Memory m p} {H : Tracks O Y} {S : Finset Y.nodes}
    {i : O.nodes} {j : Y.nodes}

theorem Describes.owner_exists (hu : Describes d Y) {t : Fin m}
    (hv : (d.read v).owner = some t) :
    ∃ i, Y.forest.set i v = true ∧ atRoot Y i = t := by
  have ha : Y.forest.active v = true := by rw [← hu.live v,hv];rfl
  obtain ⟨i,hi⟩ := Y.cover.cover v ha
  exact ⟨i,hi,Option.some.inj ((hu.name i v hi).symm.trans hv)⟩

structure Before (m : ℕ) where
  old : Sheet m
  current : Sheet m
  banked : Vector Bool m
  changed : Vector Bool m
  ticket : Vector (Ticket m) m
  advice : Vector (Advice m) m

namespace Before

structure Correct (s : Before m) (H : Tracks O Y) (S : Finset Y.nodes) (P : Draft J) : Prop where
  old : Describes s.old O
  current : Describes s.current Y
  banked : ∀ i, s.banked.get (atRoot O i) = true ↔ i ∈ H.banked
  changed : ∀ j, s.changed.get (atRoot Y j) = true ↔ j ∈ S
  ticket : ∀ v, s.ticket.get v = P.snapshot.names v
  advice : ∀ r : P.Nodes, s.advice.get r.val = P.snapshot.index r

def whereNow (s : Before m) (v : Fin m) := (s.current.read v).owner
def upcoming (s : Before m) (v : Fin m) := (s.ticket.get v).root
def same (s : Before m) (v : Fin m) := (s.advice.get (s.upcoming v)).keep

def unpaid (s : Before m) (v : Fin m) : Bool :=
  if s.banked.get v then false else
    match s.whereNow v with
    | none => false
    | some t => !(s.changed.get t) && s.same t

def reuse (s : Before m) (v : Fin m) : Bool :=
  match (s.old.read v).owner with
  | none => false
  | some t => s.unpaid t

def extra (s : Before m) (v : Fin m) : Bool :=
  ((s.old.read v).owner == some v) && !(s.banked.get v) && !(s.unpaid v)

namespace Correct
open scoped Classical

variable {s : Before m} (h : s.Correct H S P)
include h

theorem whereNow (i : O.nodes) :
    s.whereNow (atRoot O i) = some (atRoot Y (H.whereAt i)) :=
  h.current.name _ _ (H.carry.move _ _ (O.forest.tree i).mem)

theorem upcoming (j : Y.nodes) :
    s.upcoming (atRoot Y j) = (P.home j).val := by
  rw [Before.upcoming,h.ticket]
  exact (P.lookup_home j).symm

theorem next (i : O.nodes) :
    s.upcoming (atRoot O i) = (P.home (H.whereAt i)).val := by
  rw [Before.upcoming,h.ticket]
  exact (P.snapshot.exact.area _ _).mp
    (P.legal.keeps _ _ (H.carry.move _ _ (O.forest.tree i).mem))

theorem same_iff (j : Y.nodes) :
    s.same (atRoot Y j) = true ↔ Y.forest.set j = P.shape (P.home j) := by
  rw [Before.same,h.upcoming,h.advice]
  refine ⟨fun ht => ?_,P.snapshot.kept _⟩
  have hs := P.snapshot.same (P.home j) ht
  have hi := Y.cover.unique (Y.forest.tree j).mem ((congrFun hs _).trans (P.legal.home_mem j))
  exact (congrArg Y.forest.set hi).trans hs

theorem stays (i : O.nodes) :
    s.unpaid (atRoot O i) = true ↔ H.stays S P.home P.shape i := by
  rw [Before.unpaid,h.whereNow]
  by_cases hb : i ∈ H.banked
  · rw [ite_eq_left ((h.banked i).mpr hb)]
    simp [Tracks.stays,hb]
  rw [ite_eq_right (mt (h.banked i).mp hb)]
  change (!(s.changed.get (atRoot Y (H.whereAt i))) && s.same (atRoot Y (H.whereAt i))) =
    true ↔ _
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h.changed,h.same_iff]
  simp [Tracks.stays,hb]

theorem unpaid (i : O.nodes) :
    s.unpaid (atRoot O i) = true ↔ i ∉ H.paid S P := by
  rw [h.stays]
  refine ⟨fun hi hh => ?_, Tracks.unused⟩
  rcases Finset.mem_union.mp hh with hb|hx
  · exact hi.1 hb
  exact (Finset.mem_filter.mp hx).2.2 hi

theorem extra_iff (i : O.nodes) :
    s.extra (atRoot O i) = true ↔ i ∈ H.extra S P := by
  simp only [Before.extra,h.old.name i (atRoot O i) (O.forest.tree i).mem,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,beq_iff_eq,true_and,h.banked,h.stays,
    Tracks.extra, Tracks.extras,Finset.mem_filter,Finset.mem_univ]

theorem extras (v : Fin m) :
    s.extra v = true ↔ ∃ i ∈ H.extra S P, atRoot O i = v := by
  constructor
  · intro hv
    have hn := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      (show (((s.old.read v).owner == some v) && !(s.banked.get v) && !(s.unpaid v)) = true
        from hv)).1
    obtain ⟨i,_,rfl⟩ := h.old.owner_exists (beq_iff_eq.mp hn.1)
    exact ⟨i,(h.extra_iff i).mp hv,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact (h.extra_iff i).mpr hi

theorem reuse_at {v : Fin m} (hr : P.shape r v = true) :
    s.reuse v = true ↔ H.reuse S P r := by
  constructor
  · intro hu
    rw [Before.reuse] at hu
    cases ho : (s.old.read v).owner with
    | none => rw [ho] at hu;contradiction
    | some t =>
      obtain ⟨i,hi,rfl⟩ := h.old.owner_exists ho
      rw [ho] at hu
      exact ⟨i,(h.unpaid i).mp hu,H.affected hi hr⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨hb,_,hs⟩ := Tracks.unused hi
  have hv : O.forest.set i v = true := by rw [H.untouched i hb,hs]; exact hr
  rw [Before.reuse,h.old.name i v hv]
  exact (h.unpaid i).mpr hi

/-- Test reuse just at the least vertex in a new component.
No existential search over the old components is needed. -/
theorem reuse_iff (r : P.Nodes) :
    s.reuse r.val = true ↔ H.reuse S P r :=
  h.reuse_at ((Graph.mem ..).mpr (.refl ..))

end Correct
end Before
end Rank2.UniformForest
