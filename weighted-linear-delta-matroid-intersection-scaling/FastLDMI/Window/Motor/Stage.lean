import FastLDMI.Window.Motor.Nodes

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

def labels (v : Axis V) (p : Foil.Plate V K) (D : Decision V K) :=
  Spool.fill v fun i =>
    ⟨if D.mode i = .full then D.group i else p.m i,steps [
      .read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.write]⟩

def prices (v : Axis V) (p : Foil.Plate V K) (D : Decision V K) (u : ℤ) :=
  Spool.fill v fun i => ⟨D.next p.m p.q u i,steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
    .read,.read,.read,.read,.read,.read,.read,.mul,.add,.write]⟩

def step (v : Axis V) (mate : V → V) (p : Foil.Plate V K) (D : Decision V K) (u : ℤ)
    (ρ : V → V → Result K) (E : Finset V) :=
  let r := matrix v mate p D
  let f := normal v p D
  let l := nodes v p D u ρ E r.value f.value
  let a := labels v p D
  let q := prices v p D u
  (⟨⟨a.value,q.value,l.value⟩,r.cost+f.cost+l.cost+a.cost+q.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ :
      Result (Foil.Plate V K))

theorem step_ok (v : Axis V) (D : Decision V K) (u : ℤ) (r : Probes ρ x.B κ)
    (p : Skin P Y x) :
    let z := step v P.mate (plate x) D u ρ (joins x.m D)
    z.value = plate (compose P.mate x D u) ∧
    z.cost ≤ 450*(v.len+1)+(600+2*κ)*rank v.len x.m D := by
  obtain ⟨a,b⟩ := matrix_ok v P.mate x D
  obtain ⟨e,h⟩ := normal_ok v x D
  obtain ⟨o,t⟩ := nodes_ok v D u r p
  have l : (labels v (plate x) D).cost ≤ 7+v.len*17 := Spool.array v (rename x D) 12
  have q : (prices v (plate x) D u).cost ≤ 7+v.len*35 := Spool.array v (D.next x.m x.q u) 30
  simp only [step,a,e,o,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

end Motor

end
end FastLDMI.Gliding
