import FastLDMI.Window.Warm.Track

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

namespace Roster
variable {g₁ : V → ℕ} {r₁ : V → V}

theorem Phase.advance (u : F.Phase s n P g r) (v : Persists s t)
    (a : F.FirstUp n i) (h : F.Slice s t i g g₁) (o : F.Receive t i r r₁)
    (p : F.Ready D) (w : s.Valid M) (y : Settled M t (P ∪ F.grant i)) :
    F.Phase t (F.stamp i) (P ∪ F.grant i) g₁ r₁ := by
  have b := u.made₁ v a h y
  have k (j) (l : F.active j) (e : F.stamp j ≤ F.stamp i) :
      0 < t.stamp (r₁ j) ∧ g₁ (r₁ j) = F.stamp j ∧ t.readout (F.read j) (r₁ j) ≠ 0 ∧
      ∀ x, 0 < t.stamp x → t.readout (F.read j) x ≠ 0 → t.stamp (r₁ j) ≤ t.stamp x := by
    by_cases z : j = i
    · subst j
      exact ⟨o.live,h.new _ (u.unseen v a _ o.live o.hit),o.hit,o.early⟩
    have q := (a.past j l e).resolve_left z
    have y := u.live _ l q
    rw [o.old _ z,h.old _ y,v.readout y,v.stamp _ y]
    refine ⟨y,u.assign _ l q,u.hit _ l q,?_⟩
    intro x m o
    by_cases t : 0 < s.stamp x
    · rw [v.readout t] at o
      rw [v.stamp _ t]
      exact u.early _ l q _ t o
    exact (lt_of_le_of_lt (w.book.bound (some (r j))) (v.fresh x m t)).le
  exact ⟨⟨u.first.trans a.higher.le,u.capacity₁ v a h,u.order₁ v a h w,
    fun _ x _ y => b.read p x y,fun _ x y => (k _ x y).1,fun _ x y => (k _ x y).2.1,
    fun _ x y => (k _ x y).2.2.1,fun _ x y => (k _ x y).2.2.2⟩,u.cover.grow a,b⟩

/-- Each previously requested cut survives all later extensions. -/
theorem Slice.cut (l : F.Slice s t i g g₁) (v : Persists s t) (u : s.Valid M)
    (a : Cut s g k m) (e : k < F.stamp i) (r : m ≤ s.last) :
    Cut t g₁ k m := by
  intro b w
  by_cases y : s.known b
  · rw [(v.known y).2,Phase.keep l y]; exact a b y
  cases b with
  | none => exact (y s.known_none).elim
  | some j =>
    have p := v.fresh j w y
    rw [bucket,l.new _ p]
    exact iff_of_false (lt_of_le_of_lt r p).not_ge e.not_ge

/-- A cut at a gap between two old stamps ends at the tail of the current tape. -/
theorem Phase.gap (u : F.Phase s n P g r) (w : s.Valid M)
    (v : n ≤ k) : Cut s g k s.last :=
  fun a x => iff_of_true (w.book.bound _) ((u.capacity a x).trans v)

end Roster

end
end FastLDMI.Gliding
