import NR53.DeckPorts
import NR53.DeckReady

/-! The addresses sent to the inverse computation distinguish the two terminals and the pivot and response of every selected child, including same-side terminals. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
open Pool Wedge.Recover
variable {K : Type} {N : ℕ}

variable {V : Type} {c : Channels F IDs V N}
  {f : Gates V → ℕ}

structure Addresses (x : Deck) (c : Channels F IDs V N) (f : Gates V → ℕ) : Prop where
  test : f none = N+1
  source : f (some none) = N
  anchor : ∀ i, f (some (some (i,false))) = (c.pin i).val
  varies : ∀ i, f (some (some (i,true))) < N
  fixed : ∀ i, x.flex (c.pin i).val = false
  active : ∀ i, x.flex (f (some (some (i,true)))) = true

theorem labeled (p : Addresses x c f) (a : Names x f) (d : x.n false = x.n true) :
    Labeled c (a.combined d) (x.tags N) := by
  have l : (x.tags N).1.1 = (Pool.slot (a.combined d) none).val := by
    have r := a.locate d none
    rw [p.test] at r
    exact r
  have r : (x.tags N).1.2 = (Pool.slot (a.combined d) (some none)).val := by
    have v := a.locate d (some none)
    rw [p.source] at v
    exact v
  refine ⟨l,r,?_,?_,fun i => ?_,fun i => ?_⟩
  · rw [l,a.value,p.test]
    simp [code]
  · rw [r,a.value,p.source]
    simp [code]
  · rw [a.value,p.anchor]
    simp [code,p.fixed]
  rw [a.value]
  simp [code,p.varies,p.active]

end Deck
end NR53.Recovery
