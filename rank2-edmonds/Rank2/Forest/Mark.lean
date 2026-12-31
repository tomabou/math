import Rank2.Forest.Pass

/-! The first and second tables can be read before the failed inactive
positions are marked. Marking changes their classification without
changing the projection used by any of the tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Atlas
open Internal

variable {K J H I : Type} [Field K] {m : ℕ}
    {C : Mid m K} {R : Matrix (Line m) J K} {b : Right m K}
    {F : Atlas m H}

def mark (F : Atlas m H) (u : Support m) : Atlas m H :=
  {F with passive := fun i => !F.active i && !u i, blocked := fun i => !F.active i && u i}

theorem Valid.mark (h : F.Valid C b R) (u : Support m) : (F.mark u).Valid C b R := by
  refine ⟨h.live,h.zeroRight,?_,?_,?_,?_,h.cover,h.inside,h.apart,h.oriented,
    h.pivot,h.input,h.line,h.closed⟩
  · intro i hi
    simp [Atlas.mark] at hi
    exact hi.1
  · intro i hi
    simp [Atlas.mark] at hi
    exact hi.1
  · intro i hi
    simp [Atlas.mark] at hi
    simp [Atlas.mark,hi.2]
  · intro i hi
    change F.active i = false at hi
    cases hu : u i <;> simp [Atlas.mark,hu,hi]

theorem Valid.passive_mask (h : F.Valid C b R) :
    mask F.passive K + mask F.blocked K = mask (fun i => !F.active i) K := by
  ext i j
  by_cases he : i = j
  · subst j
    cases ha : F.active i.1
    · rcases h.exhausted _ ha with hp|hp
      · simp [mask,ha,hp,h.separate _ hp]
      · simp [mask,ha,hp,h.separate.symm _ hp]
    · simp [mask,ha,h.passive.symm _ ha,h.blocked.symm _ ha]
  · simp [mask,he]

variable [Fintype H]

theorem Valid.mark_Q (h : F.Valid C b R) (u : Support m) :
    (F.mark u).Q C b = F.Q C b := by
  rw [Q,Q,projection,projection,(h.mark u).passive_mask,h.passive_mask]
  rfl

theorem Valid.mark_exterior (h : F.Valid C b R) (u : Support m) (i : F.Chosen) :
    (F.mark u).exteriorTable C b i = F.exteriorTable C b i := by
  simp only [exteriorTable,h.mark_Q]
  rfl

def flag (F : Atlas m H) (C : Mid m K) (b : Right m K) : Support m := by
  classical
  exact fun i => decide (∃ j q, (C*F.Q C b) (i,j) q ≠ 0)

def tested (F : Atlas m H) (C : Mid m K) (b : Right m K) := F.mark (F.flag C b)

theorem Valid.second_ok (h : F.Valid C b R) :
    mask (F.tested C b).passive K * C * (F.tested C b).Q C b = 0 := by
  rw [Matrix.mul_assoc,tested,h.mark_Q]
  ext ⟨i,j⟩ q
  rw [mask_mul]
  split
  · rename_i he
    simp [Atlas.mark,flag] at he
    have e : ∀ j q, (C*F.Q C b) (i,j) q = 0 := by simpa using he.2
    exact e j q
  · rfl

theorem marked_entry {i : Fin m} (he : (F.tested C b).blocked i = true) :
    F.active i = false ∧ ∃ j q, (C*F.Q C b) (i,j) q ≠ 0 := by
  simpa [tested,mark,flag] using he

theorem Valid.pass (h : F.Valid C b R) {L : Matrix I (Line m) K} {t : Fin m → K}
    {good : F.Chosen → Prop} (hf : L * F.Q C b = 0)
    (he : ∀ i, good i → F.exteriorTable C b i = 0)
    (hi : ∀ i : F.Chosen, good i → Vanishes ((F.tree i).predicted C b) C b (F.set i) t) :
    (F.tested C b).Passed L C b t good := by
  refine ⟨?_,h.second_ok,?_,hi⟩
  · rw [tested,h.mark_Q,hf]
  · intro i hh
    exact (h.mark_exterior (F.flag C b) i).trans (he i hh)

end Rank2.Forest.Atlas
