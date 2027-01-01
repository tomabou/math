import FastLDMI.Window.Reporter.Weight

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
variable {u₀ : Axis (H V)} {a : Indexing V} {hi lo : List (H V)}

def stamp (v : Axis (H V)) (a : Indexing V) :=
  Spool.fill v fun i => ⟨pages a i,steps [
    .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.write]⟩

def route (v : Axis (H V)) (m : V → V) (a : Indexing V) :=
  Spool.fill v fun i => ⟨keep m a i,steps [
    .read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,
    .read,.read,.read,.jump,.write]⟩

theorem stamp_ok (v : Axis (H V)) (a : Indexing V) :
    (stamp v a).value = pages a ∧ (stamp v a).cost ≤ 7+v.len*15 :=
  Spool.fill_ok v _ _ (n:=10) (fun i => rfl) (fun _ => le_rfl)

theorem route_ok (v : Axis (H V)) (m : V → V) (a : Indexing V) :
    (route v m a).value = keep m a ∧ (route v m a).cost ≤ 7+v.len*20 :=
  Spool.fill_ok v _ _ (n:=15) (fun i => rfl) (fun _ => le_rfl)

structure Signed (z : Store V K) (t : Finset V) (order : List V)
    (r : Clerk (H V) K × (H V → Bool)) (b : ℕ) : Prop where
  accurate : r.1.Accurate z t (tariff b)
  files : ∃ a, Schedule z order a ∧ r.1.sheets = pages a ∧ r.2 = keep z.m a

def report (v : Axis V) (u₀ : Axis (H V)) (m σ : V → V) (q : V → ℤ) (d : Decision V K)
    (r : H V → ℕ) (burst t : Finset V) (ρ ρ' : V → V → Result K) :=
  let f := setup u₀ m q ρ t
  let g := setup u₀ σ q ρ' t
  let h := vector u₀ m q d
  let j := write v u₀ m σ r burst
  let s := stamp u₀ j.value
  let y := route u₀ m j.value
  (⟨(⟨f.value,g.value,h.value,s.value⟩,y.value),
    f.cost+g.cost+h.cost+j.cost+s.cost+y.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.write,.write,.write,.write,.write,.write,.write]⟩ :
        Result (Clerk (H V) K × (H V → Bool)))

theorem report_ok (u₀ : Axis (H V)) (a : Arrival z t) (w : Coverage Y z order d X)
    (s : order.Perm v.indices) {ρ' : V → V → Result K}
    (p : Motor.Probes ρ z.B (Carry.price b))
    (q : Motor.Probes ρ' (release z).B (Carry.price b)) :
    let j := report v u₀ z.m (scatter z) z.q (undo z) (rank order) (Motor.opened z) t ρ ρ'
    Signed z t order j.value b ∧
      j.cost ≤ 300*(v.len+1)+(Motor.opened z).card*(120*(v.len+1)) := by
  obtain ⟨e,i⟩ := setup_ok u₀ z.m z.q ρ t
  obtain ⟨f,j⟩ := setup_ok u₀ (scatter z) z.q ρ' t
  obtain ⟨g,k⟩ := vector_ok u₀ z
  obtain ⟨y,l⟩ := write_ok u₀ a w s
  let c := write v u₀ z.m (scatter z) (rank order) (Motor.opened z)
  obtain ⟨r,m⟩ := stamp_ok u₀ c.value
  obtain ⟨h,n⟩ := route_ok u₀ z.m c.value
  change c.cost ≤ _ at l
  simp only [report,e,f,g,steps,List.length_nil,List.length_cons]
  refine ⟨⟨⟨serves t p,serves t q,rfl,?_⟩,c.value,y,r,h⟩,?_⟩
  · intro i w
    exact r.symm ▸ y.file a _ w
  have := length u₀ v
  unfold c at *
  omega

end Reporter

end
end FastLDMI.Gliding
