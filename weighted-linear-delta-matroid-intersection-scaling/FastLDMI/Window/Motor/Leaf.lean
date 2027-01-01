import FastLDMI.Window.Patch.Supply
import FastLDMI.Window.Spool.Strip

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

/-- Address map shared across all pair matrices built in this tick.
Each pair hub gets address zero and the mate gets address one. -/
def index (v : Axis V) (m : V → V) :=
  Pulse.tab v fun j => do
    let k ← Pulse.read m j
    let q ← Pulse.equal v k j
    Pulse.test q (fun _ => Pulse.ref (0:Fin 2)) (fun _ => Pulse.ref 1)

theorem index_value (v : Axis V) (m : V → V) :
    (index v m).val = address m := by
  ext j
  simp [index,Pulse.tab_val,Pulse.read,Pulse.equal,Pulse.test_val,address]

theorem index_time (v : Axis V) (m : V → V) :
    (index v m).time ≤ 4+v.len*15 := by
  apply Pulse.tab_le (n:=11); intro j
  simp only [Pulse.bind_time,Pulse.test_time];split <;> exact le_rfl

def entry (mate : V → V) (p : Foil.Plate V K) (D : Decision V K) (i j : V) :=
  let z := match p.nodes (p.m i) with
    | .pair R _ => if p.m i = i then R i j + D.row (mate i)*R (mate i) j else R i j
    | _ => 0
  (⟨z,steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.mul,.add,.read,.write]⟩ : Result K)

def line (a : V → Fin 2) (mate : V → V) (p : Foil.Plate V K) (D : Decision V K) (i : V) :=
  let h := p.m i
  let y := entry mate p D i h
  let z := entry mate p D i (mate h)
  let w := Rack.Line.publish (n:=1) a (fun j => if j = 0 then y.value else z.value)
  (⟨w.val,y.cost+z.cost+w.time+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.write,.write,.read,.write,.write]⟩ : Result (V → K))

def matrix (v : Axis V) (mate : V → V) (p : Foil.Plate V K) (D : Decision V K) :=
  let a := index v p.m
  let z := Spool.fill v (line a.val mate p D)
  (⟨Matrix.of z.value,a.time+z.cost+steps [.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ :
    Result (Matrix V V K))

theorem matrix_ok (v : Axis V) (mate : V → V) (x : Store V K) (D : Decision V K) :
    (matrix v mate (plate x) D).value = leaf mate x D ∧
      (matrix v mate (plate x) D).cost ≤ 200*(v.len+1) := by
  have v₀ (i : V) : (line (address x.m) mate (plate x) D i).value = leaf mate x D i := by
    funext j
    simp only [line,Rack.Line.publish_val,leaf,Matrix.of_apply]
    split <;> rfl
  obtain ⟨a,e⟩ := Spool.fill_ok v _ _ (n:=136) v₀ (fun _ => le_rfl)
  have w := index_time v x.m
  simp only [matrix,show (plate x).m = x.m from rfl,index_value,a,steps,List.length_cons,
    List.length_nil]
  exact ⟨rfl,by omega⟩

end Motor

end
end FastLDMI.Gliding
