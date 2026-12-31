import NR53.BadgeBoard
import NR53.Registry

/-! Ask for local ID witnesses at their actual row addresses, independently of any choice of abstract owner names in the proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Phys Wedge Wedge.Recover
variable {F : Type} [Field F] [DecidableEq F] {U H : Type} [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {P : H → FamilyOut F (Fin n)}
  {x x' : Cabinet F} {f : Fin n → Prop} {m : Fin n → Fin n}
  {i j : Fin n} {k : H} {p : ℕ}
  {α : Fin n → Fin p → Prop} {v v' : Inventory F (Fin p) n}
  {Q : H → Tagged F (Fin n) (Fin p)} 
open scoped Classical

def Readable (α : Fin n → Fin p → Prop) (v : Inventory F (Fin p) n) (x : Cabinet F)
    (f : Fin n → Prop) :=
  ∀ j, currentPin n x j = j → ¬f j →
    ∃ q, Badge α v (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) j
      {i | currentPin n x i = j} q

theorem Readable.hubs (a : InputOK R x.1.1.1.1) :
    Readable α v x f ↔ ∀ k ∈ others R f,
      ∃ q, Badge α v (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (R.hub k)
        {i | R.ofAxis i = k} q := by
  rw [Readable,(printed a).1]
  constructor
  · intro b k e
    rw [by_hub];exact b _ (congrArg R.hub (R.own k)) e
  · intro b j t e
    have r : R.hub (R.ofAxis j) = j := t
    have h : R.ofAxis j ∈ others R f := by
      change ¬f (R.hub (R.ofAxis j));rwa [r]
    have k := b _ h
    rw [by_hub,r] at k
    exact k

theorem Readable.full (a : Readable α v x f) (q : Stacked R x P) :
    ∃ Q : H → Tagged F (Fin n) (Fin p),
      Loaded R (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (fun i => forget (Q i)) ∧
      Badged α v R (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (others R f) Q := by
  have d (k : H) : ∃ t : Tagged F (Fin n) (Fin p),
      Shelf (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (R.hub k) {i | R.ofAxis i = k} (forget t) ∧
      (k ∈ others R f → Badge α v (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (R.hub k)
        {i | R.ofAxis i = k} t) := by
    by_cases e : k ∈ others R f
    · obtain ⟨t,m⟩ := (hubs q.root.data).mp a k e
      exact ⟨t,m.shelf,fun _ => m⟩
    refine ⟨fun _ => P k,?_,fun h => (e h).elim⟩
    rw [show forget (fun _ : Finset (Fin p) => P k) = P k by
      funext w b x y;exact propext ⟨fun ⟨_,t⟩ => t,fun t => ⟨∅,t⟩⟩]
    exact q.saved k
  choose Q u t using d
  exact ⟨Q,u,t⟩

end NR53.Front
