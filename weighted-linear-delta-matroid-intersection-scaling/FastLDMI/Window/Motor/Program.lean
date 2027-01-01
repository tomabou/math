import FastLDMI.Window.Motor.Events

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

structure Frames (V K : Type) where
  earlier : Foil.Plate V K
  later : Foil.Plate V K
  revert : Decision V K
  lost : Finset V
  burst : Finset V

def work (v : Axis V) (mate : V → V) (p : Foil.Plate V K) (D : Decision V K) (u : ℤ)
    (ρ : V → V → Result K) :=
  let y := unions v p.m D
  let a := step v mate p D u ρ y.value
  let z := free v a.value
  let r := touching v p.m D y.value
  let e := expiring v a.value
  (⟨⟨a.value,z.value.1,z.value.2,r.value,e.value⟩,
    y.cost+a.cost+z.cost+r.cost+e.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ : Result (Frames V K))

def frames (mate : V → V) (x : Store V K) (D : Decision V K) (u : ℤ) : Frames V K :=
  let p := compose mate x D u
  ⟨plate p,plate (release p),undo p,consumed x.m D,opened p⟩

theorem work_ok (v : Axis V) (D : Decision V K) (u : ℤ) (r : Probes ρ x.B κ)
    (p : Skin P Y x) :
    let z := work v P.mate (plate x) D u ρ
    z.value = frames P.mate x D u ∧
    z.cost ≤ 850*(v.len+1)+(600+2*κ)*rank v.len x.m D := by
  obtain ⟨a,b⟩ := unions_ok v x.m D
  obtain ⟨e,h⟩ := step_ok v D u r p
  obtain ⟨i,j⟩ := free_ok v (compose P.mate x D u)
  obtain ⟨l,m⟩ := touching_ok v x.m D
  obtain ⟨f,k⟩ := expiring_ok v (compose P.mate x D u)
  simp only [work,show (plate x).m = x.m from rfl,a,e,i,l,f,steps,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

end Motor

end
end FastLDMI.Gliding
