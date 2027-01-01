import FastLDMI.Window.Motor.Lanes

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Motor
open Patch Foil MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

def rank (n : ℕ) (m : V → V) (D : Decision V K) :=
  (joins m D).card*(n+1) + ∑ h ∈ joins m D, pairs m D h

theorem vertex_ok (v : Axis V) (D : Decision V K) (u : ℤ) (r : Probes ρ x.B κ)
    (p : Skin P Y x) (h : V) :
    let y := vertex v (plate x) D u ρ (joins x.m D) (leaf P.mate x D) (Grove.row x D) h
    y.value = node P.mate x D u h ∧
    y.cost ≤ 61+(if h ∈ joins x.m D then (600+2*κ)*(v.len+1+pairs x.m D h) else 0) := by
  classical
  obtain ⟨a,t⟩ := snapshot_ok v D r p h
  by_cases e : h ∈ joins x.m D
  · simp only [vertex,if_pos e,show (plate x).m = x.m from rfl,a,steps,List.length_cons,
      List.length_nil,Nat.reduceAdd]
    exact ⟨by simp only [node,if_pos (joins_iff.mp e)]; rfl,by omega⟩
  simp only [vertex,if_neg e,steps,List.length_cons,List.length_nil,Nat.reduceAdd]
  exact ⟨by simp only [node,if_neg (mt joins_iff.mpr e)]; rfl,le_rfl⟩

def nodes (v : Axis V) (p : Foil.Plate V K) (D : Decision V K) (u : ℤ) (ρ : V → V → Result K)
    (E : Finset V) (A : Matrix V V K) (g : V → K) :=
  Spool.fill v (vertex v p D u ρ E A g)

theorem nodes_ok (v : Axis V) (D : Decision V K) (u : ℤ) (r : Probes ρ x.B κ)
    (p : Skin P Y x) :
    let y := nodes v (plate x) D u ρ (joins x.m D) (leaf P.mate x D) (Grove.row x D)
    y.value = node P.mate x D u ∧
    y.cost ≤ 68*(v.len+1)+(600+2*κ)*rank v.len x.m D := by
  let z := vertex v (plate x) D u ρ (joins x.m D) (leaf P.mate x D) (Grove.row x D)
  refine ⟨funext fun h => (vertex_ok v D u r p h).1,?_⟩
  have a := fill_cost v z
    (fun h => 61+(if h ∈ joins x.m D then (600+2*κ)*(v.len+1+pairs x.m D h) else 0))
    (fun h => (vertex_ok v D u r p h).2)
  rw [tally,← v.length_eq] at a
  exact a.trans (by unfold rank;omega)

end Motor

end
end FastLDMI.Gliding
