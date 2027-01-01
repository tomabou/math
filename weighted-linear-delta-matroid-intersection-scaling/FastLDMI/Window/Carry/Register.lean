import FastLDMI.Window.Carry.Registry

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

def collect (v : Axis V) (m : V → V) (f : V → K) (a : Motor.Frames V K) :=
  let up := Crown.kept v a.lost
  let down := Crown.kept v a.burst
  let p := pack v true m f [] up.value
  let q := pack v false a.revert.group a.revert.row p.value down.value
  (⟨q.value,up.cost+down.cost+p.cost+q.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (List (Slot V K)))

def save (v : Axis V) (m : V → V) (f : V → K) (D : Decision V K) (lost : Finset V) :=
  Spool.fill v fun i => ⟨D.rate i + (if m i ∈ lost then 0 else f i),steps [
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.read,.add,.write]⟩

theorem save_ok (v : Axis V) (m : V → V) (f : V → K) (D : Decision V K) :
    (save v m f D (Motor.consumed m D)).value = after m D f ∧
    (save v m f D (Motor.consumed m D)).cost ≤ 7+v.len*25 :=
  Spool.fill_ok v _ _ (n:=20) (fun i => by simp only [after,waiting,part,mem_compl,ite_not,Pi.add_apply]) (fun _ => le_rfl)

theorem collect_ok (z₀ : Tier.Move P Y x L D u θ) (v : Axis V) (f : V → K) :
    let g := collect v x.m f (Motor.frames P.mate x D u)
    Registry x D (compose P.mate x D u) f g.value ∧
      g.cost ≤ 52+v.len*24+(55+v.len*28)*g.value.length := by
  let z := compose P.mate x D u
  let i := Crown.kept v (Motor.consumed x.m D)
  let j := Crown.kept v (Motor.opened z)
  obtain ⟨r,a,la,da⟩ := Crown.kept_ok v (Motor.consumed x.m D)
  obtain ⟨s,b,lb,db⟩ := Crown.kept_ok v (Motor.opened z)
  have p : i.value.toFinset = Motor.consumed x.m D := by ext;simpa using r _
  have q : j.value.toFinset = Motor.opened z := by ext;simpa using s _
  have g := combine z₀ f a p b q
  let u' := pack v true x.m f [] i.value
  obtain ⟨c,d⟩ := pack_ok v true x.m f [] i.value
  obtain ⟨e,h⟩ := pack_ok v false z.m (undo z).row u'.value j.value
  have y : (collect v x.m f (Motor.frames P.mate x D u)).value = both z x.m f i.value j.value := by
    exact e.trans (by rw [show u'.value = _ from c,List.append_nil];rfl)
  refine ⟨y.symm ▸ g,?_⟩
  rw [y,both,List.length_append,List.length_map,List.length_map,Nat.mul_add]
  change i.cost+j.cost+u'.cost+(pack v false z.m (undo z).row u'.value j.value).cost+40 ≤ _
  change i.cost ≤ _ at da
  change j.cost ≤ _ at db
  change u'.cost ≤ _ at d
  omega

end Carry

end
end FastLDMI.Gliding
