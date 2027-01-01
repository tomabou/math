import FastLDMI.Window.Motor.Many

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

def Probes (ρ : V → V → MM.Result K) (B : Matrix V V K) (κ : ℕ) :=
  ∀ i j, (ρ i j).value = B i j ∧ (ρ i j).cost ≤ κ

def probe (ρ : V → V → MM.Result K) (C : Finset V) (i j : V) :=
  let r := ρ i j
  (⟨if i ∈ C ∧ j ∈ C then r.value else 0,r.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.jump,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result K)

def snapshot (v : Axis V) (m : V → V) (D : Decision V K) (ρ : V → V → MM.Result K) (h : V) :=
  let l := Crown.mask v fun i => ⟨decide (D.group i = h),
    steps [.read,.read,.read,.read,.read,.jump,.write]⟩
  let r := Rack.materialize v l.value m h fun i j => Pulse.invoke (probe ρ l.value i j)
  (⟨r.val,l.cost+r.time+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Matrix V V K))

def pairs (m : V → V) (D : Decision V K) (h : V) :=
  Hunt.Code.pairs m (family D.group h)

theorem snapshot_ok (v : Axis V) (D : Decision V K) (r : Probes ρ x.B κ)
    (p : Skin P Y x) (h : V) :
    (snapshot v x.m D ρ h).value = piece x D h ∧
      (snapshot v x.m D ρ h).cost ≤ (600+2*κ)*(v.len+1+pairs x.m D h) := by
  let C := family D.group h
  have a : Rack.Across C x.m (piece x D h) :=
    ⟨fun t => Foil.inside_scope t,fun {i j} u => by
      by_cases w : i ∈ C ∧ j ∈ C
      · exact (Foil.inside_get w.1 w.2 _).trans (p.bare _ _ u)
      exact if_neg w⟩
  let g := fun i j => Pulse.invoke (probe ρ C i j)
  have z (i j) : (g i j).val = piece x D h i j := by
    simp [g,probe,Pulse.invoke,Patch.piece,Foil.inside,(r i j).1,C]
  have y (i j) : (g i j).time ≤ 1+(κ+20) :=
    Nat.add_le_add_left (Nat.add_le_add_right (r i j).2 _) _
  obtain ⟨e,t⟩ := Crown.mask_ok v (fun i => ⟨decide (D.group i = h),7⟩)
    (C:=C) (fun _ => by simp [C,family_mem]) (n:=7) (fun _ => le_rfl)
  simp only [snapshot,steps,List.length_cons,List.length_nil,Nat.reduceAdd,e]
  refine ⟨Rack.materialize_val v h a z,?_⟩
  have k := Rack.materialize_le v C x.m h y
  change _ + (Rack.materialize v C x.m h g).time + 20 ≤ _
  change _ ≤ (600+2*κ)*(v.len+1+Hunt.Code.pairs x.m C)
  rw [show 400 + 2 * (1 + (κ + 20) + 32) = 506 + 2*κ by omega] at k
  rw [Nat.add_mul] at k ⊢
  omega

end Motor

end
end FastLDMI.Gliding
