import NR53.PinsJob
import NR53.RecoverDirect

/-! The leaf program also works after reorientation, provided the preserved normalized pair is available at the single original label. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}
variable {x : Deck} {r : V → Fin N}
open Substitute
variable {D : Grid F} {n p : ℕ} {C : Labels.Return F → Prop}

variable [DecidableEq F] {W : Type} {p : ℕ} {u : Mem F}
  {Q : Tagged F (Fin N) (Fin p)} {y : Labels.Return F}

omit [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem direct {a : Labels.Raw F W} (h : test c i a.2)
    (m : Fin p) (j : Fin N)
    (e : a.1.2.1.2.1 = m.val) (g : a.1.2.1.2.2 = j.val)
    (s : ∀ k ∈ c.area i, k ≠ c.pin i → k = j)
    (d : Direct Q m (c.area i))
    (q₀ : Realizes c.p c.s (forget Q) (stars F (c.pin i) (c.area i)))
    (l : c.pin i ∈ c.area i)
    (r : ∀ v, Q (chosen p v) = c.member i v) :
    returned c i a.2 (Labels.terminal a) := by
  obtain ⟨k,t⟩ := Function.ne_iff.mp h.nonzero
  obtain ⟨b,d₀,_⟩ := h.supported k t
  obtain rfl := s k b d₀
  apply from_shot h _ q₀ r
  · obtain ⟨q,y⟩ := Labels.terminal_value m k e g
    rw [q,y]
    exact (d k b _ l d₀).at_tip d₀ t

end NR53.Recovery.Pins
