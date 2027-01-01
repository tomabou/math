import FastLDMI.Window.Span.Available

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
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

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

theorem transport {I : Type} [Fintype I] [DecidableEq I]
    {E D : Data I K} {U W : Roster I K} {r : I → ℕ} {o : I → Record I}
    (hub : D.hub = E.hub) (source : D.c = E.c) (stamp : W.stamp = U.stamp)
    (root : W.root = U.root)
    (link : ∀ ⦃i j k⦄, U.active i → U.active k → E.hub j = E.hub i →
      W.edge k j = U.edge k j)
    (a₀ : Archive E E U r o) : Archive D D W r o := by
  intro i m₀ u₀
  rw [hub] at m₀
  obtain ⟨y₀,b₁,z₀,g₁⟩ := a₀ i m₀ u₀
  have k : W.rank = U.rank := by
    funext i;cases i with
    | none => rfl
    | some j => exact congrFun stamp j
  refine ⟨by rw [Roster.active,stamp];exact y₀,by rw [source];exact b₁,?_,?_⟩
  · simpa only [Roster.before,Roster.active,root,stamp] using z₀
  rw [hub,k]
  refine Gold.replace g₁ ?_
  intro j e d₀ y₁
  cases d₀ with
  | none => exact (congrFun source j).symm
  | some k =>
    exact congrArg Neg.neg (link (i:=i) (j:=j) (k:=k) y₀ y₁.1
      ((family_mem.mp e).trans m₀.symm)).symm

end SpanRun

end
end FastLDMI.Gliding
