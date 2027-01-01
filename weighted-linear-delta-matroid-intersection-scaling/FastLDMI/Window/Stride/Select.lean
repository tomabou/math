import FastLDMI.Window.Stride.Fall

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Stride
open MM Queue Session Arms.Dag Foil Spool
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}variable {d₀ d₁ : Board V K} {order : List V}

variable [DecidableEq K]

def choose (v : Axis V) (u : Board V K) (order : List V) (p : Slip V) :=
  let a := Crown.groups v u.info.m p.zone p.root
  let q := readForm v u.stream.echo p.key
  let y := Crown.decideRow v order a.value.2 u.info.q q.value p.len p.root
  (⟨(a.value.2,y.value),a.cost+q.cost+y.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.write,.write,.write]⟩ : Result (Finset V × Crown.Decision V K))

theorem choose_price {a w x : ℕ} (u : a ≤ 100*(n+1)) (p : w ≤ 7+n*(30*(2*b+1)+5))
    (z : x ≤ 200*(n+1)) :
    a+w+x+34 ≤ 400*(n+1)*(b+1) := by
  ring_nf at p ⊢; omega

theorem choose_ok (s : Peel P Y (· ∈ C) h l f x z) (u : Mirror P Y z d₀.high A)
    (e : d₀.stream.forms r = reading A h f) (w : Hot v.len b d₀.stream.echo)
    (p : order.Perm v.indices) :
    let a := choose v d₀ order ⟨C,h,l,r⟩
    ∃ H, Crown.Major C d₀.high.m H ∧ a.value.1 = C \ H ∧
      Crown.Ok v order C H d₀.high.m d₀.high.q (reading A h f) l a.value.2 ∧
      a.cost ≤ 400*(v.len+1)*(b+1) := by
  obtain ⟨y,c,w'⟩ := Crown.groups_ok v d₀.info.m s.left
  obtain ⟨q,b'⟩ := form_ok w r
  have q' := q.trans e
  have d : reading A h f ≠ 0 := Foil.nonzero s.ready.unit u.compatible.unit
  have m (i : V) (n : reading A h f i ≠ 0) : i ∈ C := by
    have l' := (Unroll.border_fan s.left s.support).mul (u.aligned.split s.closed).inverse
    exact (l' n).mp s.left
  obtain ⟨j,z⟩ := Crown.decide_ok y p d₀.info.q d m l h
  simp only [choose,q',c,steps,List.length_nil,List.length_cons]
  exact ⟨_,y,rfl,j,choose_price w' b' z⟩

theorem chosen (s : Peel P Y (· ∈ C) h l f x z) (u : Mirror P Y z w A)
    {m : Crown.Decision V K} (p : Crown.Ok v order C H w.m w.q (reading A h f) l m) :
    Fans (· ∈ C) z.q h f w.q m.hub m.row l A := by
  obtain ⟨_,_,a,-⟩ := s.valid
  exact ⟨s.left,p.member,a.positive,s.support,s.ready,u.compatible,
    u.aligned.split s.closed,p.pivots,p.norm⟩

end Stride

end
end FastLDMI.Gliding
