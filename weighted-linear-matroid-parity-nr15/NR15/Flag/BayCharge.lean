import NR15.Flag.BayStep
import NR15.Flag.BayEcho
/-! The final charge comparison for actual chronological streams.
Its two local hypotheses are retention and the measured active
leg relation along each marked slot edge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Flag.Aux.Pulse
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {V : Logbook x} {W : Logbook y}
    {L : Type} {B : Finset L} {ν : L → Fin n}

theorem Flows.allows (v : Flows p ν B V) (u : Log) (N R h : ℕ) :
    Meter.Allows p (meter p V) u ν B N R h := by
  obtain ⟨G,t⟩ := v
  intro q _
  refine ⟨regular p q,?_⟩
  intro j l b m
  have k := Nat.le_of_lt_succ b
  have u := reach t (current k).1 (card_pos.mp m)
  rw [finish_at k] at u
  obtain ⟨w,a,e⟩ := u.certificate
  refine ⟨w,a,?_⟩
  dsimp only [meter]
  unfold finish at e
  rw [e,Nat.add_sub_cancel,amount,cell_here (under.self p q)]
  exact Nat.sub_le _ _

include p₀ p₁ a g₀
theorem charge (c : Clean p₀ ν B Z) (v : Flows p₀ ν B V) (e : Mirrors p₀ p₁ V W u σ)
    (w : Level.count x ≤ R) (w' : Level.count y ≤ R) (l : n ≤ N) (l' : m ≤ N) (h : ℕ) :
    (meter p₀ V).asset N R h + (meter p₀ V).spent N R h (cut p₀ u) +
      (meter p₁ W).spent N R h (base p₀ p₁ u σ) ≤
    (meter p₁ W).asset N R h + Meter.allowance N R h #B (losses N R x u Z) :=
  Meter.change p₀ p₁ g₀ a c (v.allows _ _ _ _) l w l' w' (matched p₀ p₁ g₀ a e)

end NR15.Flag.Aux.Ridge

