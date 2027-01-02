import NR15.Contact.Relabel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

def feed (y : Branched.Sheet F) := instruction y.2

/-- Map the physical axes through a genuine archive step including deletions. -/
structure Port (y : Branched.Sheet F) (a : Layout p S n) (J K : Selection p)
    (T : Selection r) (C : Matrix (Fin n) (Fin n) F) (e : Fin (size (sent y)) ↪ Fin n) : Prop where
  correct : Flip.Correct (feed y) (readable n y.2.2) (leafBits n y.2.2)
    (a.used (J ∆ K) T).reverse
  pivot : Principal (a.used (J ∆ K) T).reverse (readable n y.2.2) C
  alt : Alt C
  colors : ∀ i : Fin n, leafBits n y.2.2 i = true ↔ i.val < y.1.1.1.1.1.2
  rename : Relabel (sent y) a
    (switched (leafBits n y.2.2) (a.used (J ∆ K) T).reverse) C e

theorem relabel {y : Request F} {b : Layout p T n} {e : Fin (size y) ↪ Fin n}
    (o : Relabel y b s C e) (a : Layout p S n) (h : b.leg = a.leg) :
    Relabel y a s C e :=
  ⟨o.outputs,o.back,h ▸ o.real⟩

def out (y : Branched.Sheet F) (π : Aux.Table F) :=
  move (feed y,π) (order (sent y))

namespace Port
variable {y : Branched.Sheet F} {e : Fin (size (sent y)) ↪ Fin n}
variable (b : Port y a J K T C e)
include b

theorem same (j : Fin n) (g : j ∈ Set.range a.leg) :
    ∃ i : Fin (size (sent y)), e i = j ∧ pos (sent y) j.val = i.val ∧
    restrict F e (axis F j) = axis F i := by
  obtain ⟨i,rfl,_⟩ := b.rename.real j g
  exact ⟨i,rfl,b.rename.back i,restrict_axis i⟩

theorem prepare (u : Aux.Stored (readable n y.2.2) y.1.1.1.1.1.2 Z π)
    (q : Aux.Supported π Z (Set.range a.leg \ a.domain (J ∆ K) T)) :
    Ready (feed y) π (readable n y.2.2) C (leafBits n y.2.2) Z
      (a.used (J ∆ K) T).reverse := by
  refine ⟨labels b.colors u,b.correct,b.pivot,b.alt,?_⟩
  intro i g j v
  by_contra t
  exact (q i g j t).2 (List.mem_reverse.mp v)

theorem updates (u : Aux.Stored (readable n y.2.2) y.1.1.1.1.1.2 Z π)
    (q : Aux.Supported π Z (Set.range a.leg \ a.domain (J ∆ K) T)) :
    Aux.Updated (actual y) (rows (sent y)) (restrict F e) Z π (out y π) := by
  rw [actual_eq]
  apply (b.prepare u q).move b.rename.outputs
  exact fun i g j v => b.rename.real j (q i g j v).1

end Port


end NR15.Contact
