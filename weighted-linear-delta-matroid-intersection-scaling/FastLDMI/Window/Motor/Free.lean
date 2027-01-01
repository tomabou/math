import FastLDMI.Window.Motor.Stage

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

def lower (p : Foil.Plate V K) (i : V) := packet (p.nodes (p.m i))

def lift (v : Axis V) (p : Foil.Plate V K) :=
  Spool.fill v fun i =>
    ⟨match lower p i with
      | some (y,_) => y.m i
      | none => p.m i,
      steps [
        .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
        .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
        .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

def revive (v : Axis V) (p : Foil.Plate V K) :=
  Spool.fill v fun i =>
    ⟨match lower p i with
      | some (y,_) => y.nodes i
      | none => p.nodes i,
      steps [
        .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
        .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
        .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

def back (v : Axis V) (p : Foil.Plate V K) :=
  Spool.fill v fun i =>
    ⟨match lower p i with
      | some (_,f) => -f i
      | none => 0,
      steps [
        .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
        .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
        .read,.read,.read,.read,.read,.read,.read,.read,.mul,.write]⟩

def free (v : Axis V) (p : Foil.Plate V K) :=
  let y := lift v p
  let z := revive v p
  let f := back v p
  let off := Spool.fill v fun _ => ⟨Star.Kind.off,steps [.read,.write]⟩
  (⟨(⟨y.value,p.q,z.value⟩,⟨p.m,off.value,f.value⟩),y.cost+z.cost+f.cost+off.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.write,.write,.write,.write,.write,.write,.write,.write]⟩ :
      Result (Foil.Plate V K × Decision V K))

theorem free_ok (v : Axis V) (x : Store V K) :
    (free v (plate x)).value = (plate (release x),undo x) ∧
      (free v (plate x)).cost ≤ 125*(v.len+1) := by
  have l : (lift v (plate x)).cost ≤ 7+v.len*35 := Spool.array v (scatter x) 30
  have y : (revive v (plate x)).cost ≤ 7+v.len*35 := Spool.array v (recover x) 30
  have z : (back v (plate x)).cost ≤ 7+v.len*35 := Spool.array v (undo x).row 30
  have a := Spool.array v (fun _ => Star.Kind.off) 2
  refine ⟨rfl,?_⟩
  simp only [free,steps,List.length_cons,List.length_nil,Nat.reduceAdd]
  omega

end Motor

end
end FastLDMI.Gliding
