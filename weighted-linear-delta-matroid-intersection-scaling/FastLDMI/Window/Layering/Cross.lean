import FastLDMI.Window.Layering.Link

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

def merge (cost : ℕ) (z : Result (Out V K)) (p : Result (Board V K × List V)) :
    Result (Out V K) :=
  ⟨⟨p.value.1,p.value.2,z.value.act⟩,cost+z.cost+p.cost+60⟩

theorem Across.combine {cost : ℕ}
    (a : Across v P Y E C h r l f roots refs n b d fee d₀ d₁ cost)
    (p : Seed v P Y E (h::roots) (r::refs) n b d d₀)
    (t : Pass v P Y E roots refs n b d fee d₁ ans) :
    let s := rejoin v ans.value.board ans.value.order ⟨C,h,l,r⟩
    Pass v P Y E (h::roots) (r::refs) n b d fee d₀ (merge cost ans s) := by
  obtain ⟨A,B,w⟩ := t.path
  have q := w.saved
  rw [a.note] at q
  have q' := q.read p.start.vacant (List.nodup_cons.mp p.start.nodup).1
  have c : ans.value.board.stream.events.length < 10*(v.len+1) := by
    have := p.start.capacity
    simp only [List.length_cons] at this
    have := w.count
    omega
  obtain ⟨H,k,g,s,cost'⟩ := rejoin_ok a.edge.step w.shape.mirror q' w.ordered t.busy
    a.edge.past a.edge.reverse c w.alt fee
  refine ⟨⟨_,_,a.path w s⟩,a.edge.leaving s w.shape.mirror t.deep,s.event.busy,?_⟩
  have pay := t.cost
  have down := a.payment
  simp only [paid,merge] at pay ⊢
  omega

theorem cross_ok (q : Seed v P Y E (h::roots) (r::refs) n b d d₀)
    (u : Gate P Y C h l f d₀.low o)
    (next_ok : Walks v P Y E roots n b d fee next) :
    Pass v P Y E (h::roots) (r::refs) n b d fee d₀ (cross v next d₀ h r l f o refs) := by
  obtain ⟨s,y⟩ := enter_ok u q fee
  dsimp only [cross]
  rw [s]
  exact y.combine q (next_ok _ _ y.seed)

end Layering

end
end FastLDMI.Gliding
