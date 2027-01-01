import FastLDMI.Window.Layering.Contract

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

structure Shifted (c : Bool) (m : V → V) (n b fee : ℕ) (t : Board V K)
    (o : Result (Board V K)) : Prop where
  still : Twin.Still c m n b o.value.stream
  events : o.value.stream.events = t.stream.events
  main : o.value.stream.main = t.stream.main
  forms : o.value.stream.forms = t.stream.forms
  turns : o.value.stream.turns b = t.stream.turns b + 1
  low : o.value.low = t.low
  high : o.value.high = t.high
  cost : t.paid n b fee + o.cost ≤ o.value.paid n b fee + 32

theorem shift_ok {c : Bool} (cfg : Batched.Batch β ε α N₀ v.len b)
    (w : Twin.Busy c m R v.len b d₀.stream) :
    Shifted c m v.len b (Queue.cost α ε N₀) d₀ (shift v β cfg.pos d₀) := by
  obtain ⟨a,z,l,k,r,p⟩ := Twin.step_ok w cfg
  refine ⟨a,z,l,k,r,congrArg d₀.info.atB l,congrArg d₀.info.mask l,?_⟩
  rw [shift]
  simp only [steps,List.length_cons,List.length_nil]
  simp only [Board.paid]
  unfold Session.rate at p
  omega

end Layering

end
end FastLDMI.Gliding
