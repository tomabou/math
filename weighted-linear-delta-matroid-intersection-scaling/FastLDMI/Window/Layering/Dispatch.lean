import FastLDMI.Window.Layering.Load

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
variable {β : MM.Bank} {hb : 0 < b} {next : Runner V K} {fee N₀ : ℕ}
  {ε α : ℝ} {u : Out V K} {ans : Result (Out V K)}
variable [DecidableEq K]

structure View (V K : Type) where
  tree : Store V K
  raw : Matrix V V K
  order : List V
  act : Session.Capsule V K

def combine (p q : Session.Capsule V K) : Session.Capsule V K := fun F => do
  let a ← Pulse.ref p
  let b ← Pulse.ref q
  let x ← a F
  b x

def dispatch (v : Axis V) (β : MM.Bank) (hb : 0 < b) (u : Out V K) :=
  let y := Twin.stop v β hb u.board.stream
  let z := Tables.external v u.board.info.m y.value.main
  (⟨⟨u.board.info.atB z.val,y.value.main,u.order,combine u.act y.value.act⟩,
    y.cost+z.time+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩ : Result (View V K))

def allowance (n b fee : ℕ) := 2048*((fee+600)*(n+1)^2*b)

theorem combine_ok {p q : Session.Capsule V K}
    (a : ∀ X, (p X).Ensures (· = X * A⁻¹) (replay n b fee))
    (r : ∀ X, (q X).Ensures (· = X * B⁻¹) (replay n b fee))
    (h : 0 < b) (F : Matrix V V K) :
    (combine p q F).Ensures (· = F * (B*A)⁻¹) (allowance n b fee) := by
  have w := r (p F).val
  obtain ⟨e,s⟩ := a F
  constructor
  · change (q (p F).val).val = _
    rw [w.1,e,Matrix.mul_inv_rev,Matrix.mul_assoc]
  change 2+(2+((p F).time+1+(q (p F).val).time)) ≤ _
  have t := w.2
  unfold replay at s t
  rw [show 32*(fee+600)*(n+1)^2*b = 32*((fee+600)*(n+1)^2*b) by ring] at s t
  have : 0 < (fee+600)*(n+1)^2*b := by positivity
  unfold allowance
  omega

end Layering

end
end FastLDMI.Gliding
