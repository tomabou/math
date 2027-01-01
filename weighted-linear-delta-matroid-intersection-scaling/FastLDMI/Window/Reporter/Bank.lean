import FastLDMI.Window.Reporter.Number

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
def read (q : V → ℤ) (ρ : V → V → Result K) : H V → H V → Result K
  | inl i, inl j =>
    let a := ρ i j
    ⟨if q i + q j = 0 then a.value else 0, a.cost+steps [
      .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.add,.read,.jump,.read,.read,.write]⟩
  | _,_ => ⟨0,steps [.read,.jump,.read,.jump,.read,.write]⟩

def tariff (b : ℕ) := Carry.price b + 20

def view (m : V → V) (q : V → ℤ) (ρ : V → V → Result K) (t : Finset V) :
    Bank (H V) K := ⟨Motion.head m t,Motion.source _ _,read q ρ⟩

theorem serves (t : Finset V) (a : Motor.Probes ρ x.B (Carry.price b)) :
    (view x.m x.q ρ t).Serves (display x t) (tariff b) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp [view,read,display,problem,Motion.extend,tight_apply,(a i j).1]
  rintro (i|i) (j|j)
  · exact Nat.add_le_add_right (a i j).2 _
  all_goals exact le_trans (show 6 ≤ 20 from by decide) (Nat.le_add_left _ _)

def setup (v : Axis (H V)) (m : V → V) (q : V → ℤ) (ρ : V → V → Result K)
    (t : Finset V) :=
  let a := Spool.fill (V:=H V) v fun i => ⟨Motion.head m t i,steps [
    .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,.write,.write]⟩
  let f := Spool.fill v fun i => ⟨Motion.source V K i,steps [.read,.jump,.read,.write]⟩
  (⟨⟨a.value,f.value,read q ρ⟩,a.cost+f.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Bank (H V) K))

theorem setup_ok (v : Axis (H V)) (m : V → V) (q : V → ℤ) (ρ : V → V → Result K)
    (t : Finset V) :
    (setup v m q ρ t).value = view m q ρ t ∧
    (setup v m q ρ t).cost ≤ 34+v.len*26 := by
  unfold setup
  refine ⟨rfl,?_⟩
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Spool.fill_ok v _ (Motion.head m t) (n:=12) (fun _ => rfl) (fun _ => le_rfl)).2
    (Spool.fill_ok v _ (Motion.source V K) (n:=4) (fun _ => rfl) (fun _ => le_rfl)).2) _)
  simp only [steps,List.length_cons,List.length_nil];omega

end Reporter

end
end FastLDMI.Gliding
