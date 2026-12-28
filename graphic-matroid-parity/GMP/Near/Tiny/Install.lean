import GMP.Near.Tiny.Epoch

/-!
# Correctness of numerical rebuilding
-/

namespace GMP.Near.Tiny

variable {E : Type} {k C F : ℕ} {d : Shape} {x : Kit} {y : Bins.Feed} {z : Bins.Depot}
    {v : Tape} {S : Bins.Snapshot E} {c : Bins.Cuts} {U : Short.Menu}

theorem Stored.shape (h : Stored k y z d x) : x.1.1.1 = d := by
  rw [h.table.first]
  rfl

theorem Stored.planned (h : Stored k y z d x) (c : Bins.Cuts) :
    Planned k y z (x.1.1.1,x.2,c) := by
  rw [h.shape]
  exact ⟨h.index⟩

theorem Stored.certified (h : Stored k y z d x) {a : Directory}
    (compiled : Compiled k (x.1.1.1,x.2,c) U a) (ordered : Short.Ordered U z c)
    (bound : U.width ≤ d.2) :
    Certified k y z c U (x.1,x.2,a) := by
  refine ⟨?_,h.planned c,compiled,ordered,?_⟩
  · change Built x.1.1.1 x.1
    rw [h.shape]
    exact h.table
  change U.width ≤ x.1.1.1.2
  rw [h.shape]
  exact bound

theorem install_spec (k : ℕ) (g : Bins.Gate E) : ∃ M, ∀ y z d x c U S P e v,
    Stored k y z d x → Stable d x S v → Short.Ordered U z c → U.width ≤ d.2 →
    U.Tests (Bins.file z) S g P → S.valid e →
    let r := install k g (((e,c),U.copies),v)
    Present d x r.1.1 ∧ Certified k y z c U r.1.1 ∧
    (∀ C F cols, (side S r.1.1 cols C F).valid r.1) ∧
    r.2 ≤ M * rebuilding d (Bins.owners (Bins.file z)) U.copies P := by
  obtain ⟨M,run⟩ := compile_spec k g
  refine ⟨M,?_⟩
  intro y z d x c U S P e v h valid order bound test ok
  rcases v with ⟨j,w⟩
  obtain ⟨eq,live⟩ := valid
  change j = x at eq
  subst j
  obtain ⟨compiled,time⟩ := run y z _ U S P e (h.planned c) test ok
  simp only [install,installation]
  refine ⟨⟨rfl,h.shape⟩,h.certified compiled order bound,?_,?_⟩
  · intro C F cols
    refine ⟨rfl,?_⟩
    change Valid x.1.1.1 x.2.1.2 S w
    rw [h.shape]
    exact live
  simp only [owners] at time
  rw [← h.shape,← h.index.choose_spec.chart.size]
  exact time

end GMP.Near.Tiny
