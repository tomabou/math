import FastLDMI.Window.Cruise.Extend

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}
variable {Q : Matrix V V K} {S : Bed V K} {T₁ : V → Twig V K}
  {f₁ f₂ : V → K}

def Pins (x : Store V K) (a : V → Star.Kind) (u : ℤ) :=
  ∀ i, a i = .pin → ∀ l g b t, x.nodes (x.m i) = .fork l g b t → u < l

theorem Pins.lower (w : Pins x a u) (h : l ≤ u) : Pins x a l :=
  fun i y _ _ _ _ g => h.trans_lt (w i y _ _ _ _ g)

theorem Pins.quiet (w : Pins x a 1) (p : Glide P Y t c θ x L a f) :
    Quiet (stage P.mate x (cruise x.m a f) 1) := by
  intro i
  rw [← Patch.packet_eq p.motion]
  cases e : Arbor.below (compose P.mate x (cruise x.m a f) 1) i with
  | none => rfl
  | some y =>
    obtain ⟨b,g⟩ := y
    obtain ⟨s,r,-⟩ := Patch.opening p.motion e
    exact (lt_irrefl _ (w i s _ _ _ _ r)).elim

theorem Pattern.pin (e : Pattern P Y x L a f g l y)
    (w : Pins x a (l+1)) : Pins y a 1 := by
  intro i h v g₁ b c₁ z
  rw [e.names,e.keep ((e.same (e.fixed i)).trans h)] at z
  cases u : x.nodes (x.m i) with
  | point | pair => rw [u] at z;contradiction
  | fork =>
    have r := w i h _ _ _ _ u
    rw [u,shorter,Twig.fork.injEq] at z
    omega

def sailing (mate : V → V) (x : Store V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) :
    Store V K :=
  if l = 0 then x else
    ⟨⟨x.m,prices x.m a x.q l,contact x f l⟩,
      knit mate x a (through x.m x.q f l) (instant x.m x.q f (l-1)) l⟩

end Cruise

end
end FastLDMI.Gliding
