import FastLDMI.Window.Layering.Across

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

variable {cost : ℕ} {d₂ : Board V K} {f₀ : V → K} {refs' : List V}

theorem Across.link
    (a : Across v P Y E C h r l f roots refs n b d fee d₀ d₁ cost)
    (p : Path v P Y E refs b d fee d₁ u A B)
    (w : Stride.Return v b T C H h k l f g d₁.low A u.order order u.board d₂) :
    turn A h f k g * Queue.forward d₀.stream.events = Queue.forward d₂.stream.events * B := by
  have frow : Row C h f := ⟨a.edge.step.left,a.edge.step.ready.unit,a.edge.step.support⟩
  have next_link := p.link
  rw [a.event,Queue.forward_cons,frow.descending] at next_link
  rw [w.event.events,Queue.forward_cons,Row.rise,Conform.turn,Matrix.mul_assoc,
    Matrix.mul_assoc,next_link,Matrix.mul_assoc]

theorem Across.path
    (a : Across v P Y E C h r l f roots refs n b d fee d₀ d₁ cost)
    (p : Path v P Y E refs b d fee d₁ u A B)
    (w : Stride.Return v b T C H h k l f g d₁.low A u.order order u.board d₂) :
    Path v P Y E (r::refs) b d fee d₀ ⟨d₂,order,u.act⟩ (turn A h f k g) B := by
  refine ⟨.edge a.edge.step p.shape w.join w.fans a.edge.active,?_,a.link p w,p.capsule,
    ?_,w.perm,?_,w.event.turns.trans p.turns⟩
  · have s := p.saved
    rw [a.note] at s
    change Saved _ _ _ d₂.stream.forms
    rw [w.forms]
    exact s.pull a.edge.step.ready.unit k g
  · change Alt d₂.stream.main
    rw [w.contact]
    exact Table.inBasis_alt p.alt _
  change d₂.stream.events.length ≤ _
  rw [w.event.events,List.length_cons,List.length_cons]
  exact Nat.succ_le_succ p.count

end Layering

end
end FastLDMI.Gliding
