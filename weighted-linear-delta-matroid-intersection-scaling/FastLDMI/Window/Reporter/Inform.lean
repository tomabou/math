import FastLDMI.Window.Reporter.Notice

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

theorem length (u₀ : Axis (H V)) (v : Axis V) : u₀.len = v.len+v.len := by
  rw [u₀.length_eq,v.length_eq];simp [H]

def inform (v : Axis V) (u₀ : Axis (H V)) (m σ : V → V) (r : H V → ℕ)
    (burst : Finset V) (h : V) : Result (Leaf V) :=
  if h ∈ burst then
    let i := maximum m r h v.indices
    let k := σ i.value
    let g := partition u₀ m σ h k
    ⟨some (k,g.value),i.cost+g.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩
  else ⟨none,steps [.read,.read,.read,.jump,.write]⟩

theorem inform_ok (u₀ : Axis (H V)) (a : Arrival z t) (w : Coverage Y z order d X)
    (s : order.Perm v.indices) (h : V) :
    let g := inform v u₀ z.m (scatter z) (rank order) (Motor.opened z) h
    Notice z order h g.value ∧ g.cost ≤ 5+(if h ∈ Motor.opened z then 120*(v.len+1) else 0) := by
  by_cases e : h ∈ Motor.opened z
  · obtain ⟨p,y,f,b⟩ := Motor.mem_opened.mp e
    obtain ⟨m,l,j⟩ := chosen a w p b s
    obtain ⟨r,q⟩ := partition_ok u₀ m.subset
    obtain ⟨_,_,n⟩ := maximum_ok (rank order) p v.indices
    simp only [inform,if_pos e,steps,List.length_cons,List.length_nil]
    refine ⟨.active ⟨p,b,m,l,j,r⟩,?_⟩
    rw [length u₀ v] at q
    change (maximum z.m (rank order) h v.indices).cost = 3+20*v.len at n
    omega
  simp only [inform,if_neg e]
  exact ⟨.quiet e,le_rfl⟩

def write (v : Axis V) (u₀ : Axis (H V)) (m σ : V → V) (r : H V → ℕ) (burst : Finset V) :=
  (Index.ofAxis v).fill none (inform v u₀ m σ r burst)

theorem write_ok (u₀ : Axis (H V)) (a : Arrival z t) (w : Coverage Y z order d X)
    (s : order.Perm v.indices) :
    let g := write v u₀ z.m (scatter z) (rank order) (Motor.opened z)
    Schedule z order g.value ∧ g.cost ≤ 8+12*v.len+(Motor.opened z).card*(120*(v.len+1)) := by
  let fn := inform v u₀ z.m (scatter z) (rank order) (Motor.opened z)
  have p (i : V) : (fn i).cost ≤ 5+120*(v.len+1) :=
    (inform_ok u₀ a w s i).2.trans (by split <;> omega)
  have b := ((Index.ofAxis v).fill_spec none fn (fun i => (fn i).value)
    (fun _ => rfl) p).1
  refine ⟨?_,?_⟩
  · change Schedule z order ((Index.ofAxis v).fill none fn).value
    rw [b]
    exact fun h => (inform_ok u₀ a w s h).1
  have y := sum_le_sum (s:=univ) (fun i _ => (inform_ok u₀ a w s i).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← v.length_eq,
    ← sum_filter] at y
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id] at y
  unfold write
  rw [Index.cost,show (Index.ofAxis v).len = v.len from rfl]
  omega

end Reporter

end
end FastLDMI.Gliding
