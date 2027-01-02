import NR53.PinsTwo
import NR53.RecoveryReturn

/-! The physical branch output on the compiled selection is normalized by the very same query. The selected child labels are the actual masks sent back by the recursive program. -/
set_option autoImplicit false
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
    {G : R.Resolution} {k : H} {pin : Fin N} {b : Fin N → F}

def response (x : Deck) (D : Grid F) (p N j : ℕ) (o : Results F IDs) : Labels.Return F :=
  Labels.answer p (x.n true)
    (o,(x.pool true F).report (x.pool false F) (x.table D) o N j (x.tags N))

theorem Two.result (h : Two x c r D Y.B (G.row k) z)
    (t : Deck.Responds x (addr c r) c c.internal g)
    (v : Substitute.Pool.Solved (x.pool true F) (x.pool false F) (x.table D)
      noneChosen noneChosen (g true) (g false) o)
    (a₀ : Function.Injective tag) (w : ∀ i, G.together k (tag i)) (d₀ : z pin = 0)
    (m : ∀ i u, Q (tag i) (chosen p u) = c.member i u) :
    let y := response x D p N pin.val o
    Shot (mount G k pin b A Q (chosen p y.2.2)) pin z y.1 (atN N y.2.1) := by
  have l := h.named.square h.physical h.regular
  have a := h.model.given t h.named l
  have q := h.model.placed h.named l
  have n := Deck.labeled h.addresses h.named l
  exact Channels.named a v h.physical.display n q a₀ w d₀ (fun i => m i _)

end NR53.Recovery.Pins
