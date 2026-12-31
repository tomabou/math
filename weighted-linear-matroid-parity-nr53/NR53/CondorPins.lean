import NR53.CondorPacket
import NR53.PinsLocal

/-! The two-singleton traversal works with the local table after the saved child families have been replaced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}
variable {x : Deck} {r : V → Fin N}
variable {D : Grid F} {d z : Fin N → F}
variable [DecidableEq F] {H : Type} {p : ℕ} {tag : V → H} {Q : H → Tagged F (Fin N) (Fin p)}
  {g : Bool → Child F IDs} {o : Results F IDs}

variable {U : Type} [Fintype U] {Y : Family F (Fin N) U} {R : Hubs Y H}
    {S : Set H} {pin : Fin N} {b : Fin N → F}
variable {C : Labels.Return F → Prop}

theorem Two.set_result (h : Two x c r D Y.B d z)
    (t : Deck.Responds x (addr c r) c c.internal g)
    (v : Substitute.Pool.Solved (x.pool true F) (x.pool false F) (x.table D)
      noneChosen noneChosen (g true) (g false) o)
    (a₀ : Function.Injective tag) (w : ∀ i, tag i ∈ S) (d₀ : z pin = 0)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u) :
    let y := response x D p N pin.val o
    Shot (onSet R S d pin b A Q (chosen p y.2.2)) pin z y.1 (atN N y.2.1) := by
  have l := h.named.square h.physical h.regular
  have a := h.model.given t h.named l
  have q := h.model.placed h.named l
  have n := Deck.labeled h.addresses h.named l
  exact Channels.set_named (R:=R) a v h.physical.display n q a₀ w d₀ (fun i => m i _)

theorem Two.set_job (h : Two x c r D Y.B d z)
    (blank : ∀ i, c.member i noneChosen 0 0 1 1)
    (a₀ : Function.Injective tag) (w : ∀ i, tag i ∈ S) (d₀ : z pin = 0)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u)
    (u : ∀ v : Labels.Return F, Shot (onSet R S d pin b A Q (chosen p v.2.2))
      pin z v.1 (atN N v.2.1) → C v) : Job x c r D p pin.val C := by
  refine ⟨h.toSites,fun g y => ?_⟩
  have t : Deck.Responds x (addr c r) c c.internal (callbacks x g) :=
    y.accept (fun _ => rfl) blank
  exact ⟨h.ready t,fun o s => u _ (h.set_result (R:=R) t s a₀ w d₀ m)⟩

end NR53.Recovery.Pins
