import FastLDMI.Window.Warm.Span

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V}  {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

namespace Roster
variable {g₁ : V → ℕ} {r₁ : V → V}

structure Slice (F : Roster V K) (s t : State V K) (i : V) (g g₁ : V → ℕ) : Prop where
  old : ∀ j, 0 < s.stamp j → g₁ j = g j
  new : ∀ j, s.last < t.stamp j → g₁ j = F.stamp i

structure Receive (F : Roster V K) (t : State V K) (i : V) (r r₁ : V → V) : Prop where
  old : ∀ j, j ≠ i → r₁ j = r j
  live : 0 < t.stamp (r₁ i)
  hit : t.readout (F.read i) (r₁ i) ≠ 0
  early : ∀ j, 0 < t.stamp j → t.readout (F.read i) j ≠ 0 → t.stamp (r₁ i) ≤ t.stamp j

namespace Phase
variable (u : F.Phase s n P g r) (v : Persists s t) (a : F.FirstUp n i)
include u a

omit [Fintype V] in
theorem silent (j : V) (l : 0 < s.stamp j) : s.readout (F.read i) j = 0 := by
  by_contra e
  exact a.higher.not_ge ((u.grant _ l i e).2.trans (u.capacity (some j) l))

include v

theorem unseen (j : V) (l : 0 < t.stamp j) (e : t.readout (F.read i) j ≠ 0) :
    s.last < t.stamp j := by
  apply v.fresh j l
  intro k
  exact e ((v.readout k _).trans (u.silent a _ k))

theorem enters (p : F.Ready D) (y : Settled M t (P ∪ F.grant i)) :
    ∃ j, s.last < t.stamp j ∧ t.readout (F.read i) j ≠ 0 := by
  obtain ⟨j,l,e⟩ := p.visible a.active (u.cover.grow a).enabled y
  exact ⟨j,u.unseen v a j l e,e⟩

variable (l : F.Slice s t i g g₁)
include l

omit [Fintype V] in
theorem capacity₁ (b : Option V) (x : t.known b) : bucket g₁ b ≤ F.stamp i := by
  cases b with
  | none => exact u.first.trans a.higher.le
  | some j =>
    change g₁ j ≤ _
    by_cases k : 0 < s.stamp j
    · rw [l.old _ k]; exact (u.capacity (some j) k).trans a.higher.le
    exact (l.new j (v.fresh j x k)).le

omit a v u in
omit [Fintype V] in
theorem keep (x : s.known b) : bucket g₁ b = bucket g b := by
  cases b
  · rfl
  exact l.old _ x

theorem order₁ (w : s.Valid M) (b d : Option V) (x : t.known b) (y : t.known d)
    (p : t.rank b ≤ t.rank d) : bucket g₁ b ≤ bucket g₁ d := by
  by_cases z : s.known d
  · have k := (v.cutoff w x).mp (p.trans ((v.cutoff w y).mpr z))
    rw [keep l k,keep l z]
    rw [(v.known z).2,(v.known k).2] at p
    exact u.order _ _ k z p
  cases d with
  | none => exact (z s.known_none).elim
  | some j =>
    rw [bucket,l.new _ (v.fresh j y z)]
    exact u.capacity₁ v a l b x

theorem made₁ (w : Settled M t (P ∪ F.grant i)) : F.Produced t g₁ := by
  intro j x k e
  by_cases z : 0 < s.stamp j
  · rw [l.old _ z]
    rw [v.vector _ z] at e
    exact u.made _ z k e
  rw [l.new _ (v.fresh _ x z)]
  exact (u.cover.grow a).support w x e

end Phase

end Roster

end
end FastLDMI.Gliding
