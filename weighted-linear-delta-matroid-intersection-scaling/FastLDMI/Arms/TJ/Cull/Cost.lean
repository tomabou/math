import FastLDMI.Arms.TJ.Cull.Walk

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

theorem charge_bound (p r t d : ℕ) :
    600*(d+1)*240*p*2+(254*p+56*d+81) +
      300000*(d+1)*(r+t+1)+(16*p+20*d+24)+30 ≤
    300000*(d+1)*(p+r+(t+1)+1) := by
  ring_nf
  omega

theorem walk_cost {x y : Reply I K}
    (p : ExecProbe o (symbols C) A L φ i j J ψ P n)
    (h : (hand o C A L φ J ψ U (i,j) P).time ≤ 254*P.size+56*Fintype.card I+81)
    (t : m ≤ bound I T S) (q : x.keep.length ≤ P.size) :
    n+(hand o C A L φ J ψ U (i,j) P).time+m+(combined o ψ x y).time+overhead ≤
    bound I ((i,j)::T) (P::S) := by
  have d := p.bound
  simp only [Dag.fee,Dag.rate,Axis.length_eq] at d
  have l : (combined o ψ x y).time ≤ 16*P.size+20*Fintype.card I+24 :=
    (combined_spec o ψ x y).2.trans (by omega)
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add d h) t) l)
    (le_refl overhead)) (charge_bound P.size (nodes S) T.length (Fintype.card I))

theorem solve (o : Order I) (p : Paint (view (symbols C) 0) A L φ)
    (d : Fade (view (symbols C) 0) univ L) (e : Series (symbols C) A L φ T J ψ S)
    (U : Finset I) :
    ∃ x n, Walk o C A L φ U T S x n ∧ n ≤ bound I T S ∧
      Result A L φ J ψ U (publish T S) x := by
  induction e generalizing U with
  | @nil L φ =>
    obtain ⟨g,y⟩ := idle_spec (K:=K) o A L φ U []
    refine ⟨_,_,.stop,?_,?_⟩
    · change _+30 ≤ 300000*(Fintype.card I+1)*1
      omega
    rw [g]
    exact base p _
  | @cons L φ i j R ξ P T J ψ S f _ ih =>
    obtain ⟨n,u⟩ := f.run o
    obtain ⟨a,b⟩ := hand_spec o p f U
    obtain ⟨r,v,_⟩ := (f.report p d).fail P.silent_zero
    let z := hand o C A L φ R ξ U (i,j) P
    obtain ⟨x,m,j,g,q⟩ := ih v (d.trans r) z.result.free
    refine ⟨_,_,.more u j,walk_cost u b g (small a),?_⟩
    rw [(combined_spec ..).1]
    exact a.cascade q

end Pay

end Cull

end
end FastLDMI.Arms.TJ
