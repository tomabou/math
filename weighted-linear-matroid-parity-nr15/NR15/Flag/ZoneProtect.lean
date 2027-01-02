import NR15.Flag.ZoneRange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N}
open Menu

def Node.fund (B : Node F N) (x : ℕ) := { B with base := x }

theorem Ready.fund (w : Ready s B) (a : B.base ≤ i) : Ready s (B.fund i) :=
  ⟨w.color,w.dark,fun j h => (w.low j h).trans_le a⟩

theorem Step.advance (w : Step s uid B e C) (a : C.base ≤ i) :
    Step s uid B e (C.fund i) :=
  { w with output := w.output.fund a, up := w.up.trans a
           acts := fun d t z c b U l g r φ G h =>
             w.acts d t z c b U l g r φ G ⟨h.pin,h.heard,h.fixed,h.outside,h.hub,h.fresh⟩ }

structure Safe (K r : ℕ) (B : Node F N) (e : Stroke F N) (C : Node F N) : Prop where
  old : support C.list false ⊆ Zone.arms K r
  active : ∀ c, e.active c ⊆ Zone.arms K r
  pin : ¬ Zone.Quiet K (named e)
  side : ∀ c i v, e.side c i v → Zone.Quiet K i ∧ i ∉ Zone.arms K r
  links : ∀ i a, e.links i a → ¬Zone.Quiet K i ∧ i < named e
  pairs : ∀ i item a b l m, e.pair i item a b l m →
    i ∈ Zone.arms K r ∧ B.base ≤ i ∧ i < C.base

theorem Safe.advance (w : Safe K r B e C) (a : C.base ≤ i) :
    Safe K r B e (C.fund i) :=
  { w with pairs := fun _ _ _ _ _ _ v => let q := w.pairs _ _ _ _ _ _ v; ⟨q.1,q.2.1,q.2.2.trans_le a⟩ }

structure Joined (B : Node F N) (d e : Stroke F N) : Prop where
  lt : named d < named e
  links : ∀ i a, e.links i a →
    (a ∈ B.chart.dom ∧ a = d.pivot ∧ i = named d) ∨
    (a ∉ B.chart.dom ∧ named d < i)

structure Protected (K r n : ℕ) (A : ℕ → Node F N) (D : ℕ → Stroke F N) : Prop where
  init : support (A 0).list false ⊆ Zone.arms K r
  each : ∀ t < n, Safe K r (A t) (D t) (A (t+1))
  last : ∀ t < n, 0 < t → Joined (A t) (D (t-1)) (D t)

namespace Protected
variable (b : Protected K r n A D)
include b

theorem old (w : t ≤ n) : support (A t).list false ⊆ Zone.arms K r := by
  cases t
  · exact b.init
  exact (b.each _ w).old

theorem lt (a : i < j) (d : j < n) : named (D i) < named (D j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : named (D j) < named (D (j+1)) := (b.last _ d (by omega)).lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with v|v
    · exact (ih v (by omega)).trans e
    exact v ▸ e

theorem linksAbove (z : t < n) {a : Fin N} (p : (D t).links i a) (j : ℕ) (w : j < t) :
    named (D j) ≤ i := by
  refine le_trans ?_ (show named (D (t-1)) ≤ i from ?_)
  · rcases Nat.lt_or_eq_of_le (show j ≤ t-1 by omega) with h|h
    · exact (b.lt h (by omega)).le
    rw [h]
  rcases (b.last t z (by omega)).links i a p with ⟨_,_,e⟩|⟨_,e⟩
  · exact e.ge
  exact e.le

theorem control (y : ∀ i, uid i ∉ Zone.arms K r) :
    Guard uid n A D (Zone.arms K r) where
  old := fun _ e => b.old e
  writable := fun _ e => (b.each _ e).active
  base := fun _ e _ _ _ _ _ _ v => let w := (b.each _ e).pairs _ _ _ _ _ _ v; ⟨w.1,w.2.1⟩
  physical := y
  pins := fun _ e v => (b.each _ e).pin (Zone.quiet v)
  named := by
    intro i a j m e
    rcases lt_trichotomy i j with v|v|v
    · exact ((b.lt v (mem_range.mp m)).ne e).elim
    · exact v
    exact ((b.lt v (mem_range.mp a)).ne e.symm).elim
  links := fun _ e _ _ p v => ((b.each _ e).links _ _ p).1 (Zone.quiet v)
  side := by
    intro t e c i v p
    have z := (b.each t e).side c i v p
    exact ⟨z.2, fun _ w h => (b.each _ w).pin (h ▸ z.1),
      fun _ w _ a => ((b.each _ w).links _ _ a).1 z.1⟩
  reuse := by
    intro t z i a p w e
    rcases (b.last t z w).links i a p with y|y
    exact y.2
    exact (y.1 e).elim
  only := by
    intro t z i a p k w e
    have h : k < t := by
      have q := ((b.each t z).links i a p).2
      rw [e] at q
      rcases lt_trichotomy k t with u|u|u
      · exact u
      · exact (q.ne (congrArg (named ∘ D) u)).elim
      exact ((b.lt u w).not_ge q.le).elim
    have eq : k = t-1 := by
      by_contra ne
      exact (b.lt (show k < t-1 by omega) (by omega)).not_ge
        ((b.linksAbove z p (t-1) (by omega)).trans e.le)
    refine ⟨by omega,?_⟩
    rcases (b.last t z (by omega)).links i a p with y|⟨_,y⟩
    exact y.1
    rw [e,eq] at y
    exact (Nat.lt_irrefl _ y).elim

end Protected
end NR15.Flag.Aux.Station

