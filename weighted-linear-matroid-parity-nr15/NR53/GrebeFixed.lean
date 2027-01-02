import NR53.GrebeBudget
import NR53.GrebeReturn
import NR53.PinsContact

/-! The root can drop empty masks regardless of how many singleton axes are mandatory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Force Skew Skew.Hubs Wedge Wedge.Recover Substitute Substitute.Pool
variable {F U H : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {x : Deck} {r : V → Fin N}
  {D : Grid F} {d z : Fin N → F} {L : Finset (Fin N)}
  {K : Matrix (Fin N) (Fin N) F}
  {Y : Family F (Fin N) U} {R : Hubs Y H} {T : Finset U}
variable [DecidableEq F] {p : ℕ} {S : Set H} {tag : V → H}
  {Q : H → Tagged F (Fin N) (Fin p)} {cost : Fin p → ℤ} {block : H → Set (Fin p)}

theorem FixedSet.distributes (h : FixedSet x c r L D K)
    (blank : ∀ i, c.member i noneChosen 0 0 1 1)
    (a₀ : Function.Injective tag) (w : ∀ i, tag i ∈ S)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u)
    (fees : ∀ j ∈ S, Recover.Priced (Q j) (block j) cost) (dis : S.PairwiseDisjoint block) :
    Groups.Distributes x c r D p 0 := by
  intro γ y o u s a
  have t : Deck.Responds x (rootId c r L) c (c.fixedRoot L) (callbacks x γ) :=
    y.accept (fun _ => rfl) blank
  have f := h.root_physical h.dim h.base
  have l := h.names.square f h.regular
  have n := h.root_model h.reserved h.apart
  have b := n.given t h.names l
  have q := n.placed h.names l
  exact root_charges a b.dim q u
    (Channels.split_ids (c:=c) (a:=tag) (Q:=Q) (b.genuine u)
      (fun i => m i _) a₀ w fees dis)

end NR53.Recovery.Pins
