import Rank2.Forest.ConnectedBatch

/-! The displacement tuple and control labels supply simultaneous
proposals and, at every successful endpoint, actual-column seals. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Component Code Run
open scoped Classical

variable {A : Wire} {H K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {m p h c t : ℕ} {C : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x : Fin m → K}
    {F : Atlas m H} {U : Finset H} {f : U → Fin p}
    {X : Code A (Point m)} {j : Storage F U} {y : Both A j.wire K}

def Storage.record (j : Storage F U) (i : U) :=
  j.get i (by simp)

def Storage.seal (j : Storage F U) (f : U → Fin p) (i : U) :=
  (j.record i).1.seal (F.tree i.val) (points_cover _) (f i)

def Storage.item (j : Storage F U) (f : U → Fin p) (X : Code A (Point m)) (i : U) :
    Job (Both A j.wire) m (Channel p) Unit :=
  (j.record i).1.job (F.tree i.val) (points_cover _) (f i) (.seq .fst X)
    (.seq .snd (j.record i).2)

def Storage.jobs (j : Storage F U) (f : U → Fin p) (X : Code A (Point m)) :=
  (serial (key (U:=U) F)).map (j.item f X)

theorem Storage.length : (j.jobs f X).length = U.card := by simp [jobs]

theorem Storage.volume :
    Job.volume (j.jobs f X) ≤ 24236 * ∑ i ∈ U, size F i := by
  rw [jobs,Job.volume,List.map_map,sum_serial,←Finset.sum_coe_sort U (size F),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact job_bound (j.record i).1 (F.tree i.val) (points_cover _) (f i) (.seq .fst X)
    (.seq .snd (j.record i).2)

theorem Storage.scope [Fintype H] (hc : Charge.Covers F) :
    Inside (Job.footprint (j.jobs f X)) F.active := by
  intro i hi
  obtain ⟨l,hl,he⟩ := areas_iff.mp hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
  exact hc.inside k.val i he

omit [DecidableEq K] in
theorem Storage.valid (he : Clear (Board.place C R v u).read (Job.tests (j.jobs f X)))
    (i : U) : Stamp.Valid (D := F.active) C R (.inner (j.seal f i)) := by
  rw [Job.tests,jobs,List.flatMap_map] at he
  exact (Stamp.valid_iff (v := v) (u := u) _).mp
    ((clear_bind.mp he) i (by simp))

theorem picked.proposals (hy : picked g c F U f C R a j y)
    (hx : Cost g X a x 0 t) (hh : t+(4*c+20)+3 ≤ h) (v u : Probe p K) :
    ∀ l ∈ j.jobs f X, Job.Proposal g h y (Board.place C R v u) x l := by
  intro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨b,hb,hb',he⟩ := hy.2 i (by simp)
  refine job_ok v u he ⟨?_,hx.low⟩ ⟨?_,hb'⟩ hh
  · have hp : Meets (Code.fst.run (height g) y) a 0 0 := ⟨hy.1,le_rfl,le_rfl⟩
    exact seq_meets hp hx.run
  · have hp : Meets (Code.snd.run (height g) y) y.2 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact (seq_meets hp hb).weaken le_rfl (Nat.zero_le _)

end Rank2.Forest.Inner
