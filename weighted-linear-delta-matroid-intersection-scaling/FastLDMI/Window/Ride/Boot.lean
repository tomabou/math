import FastLDMI.Window.Ride.Fund

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Ride
open Patch Foil DTree Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}
variable {y₀ y₁ : Cab V K}

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}

structure Loaded (v : Axis V) (Y : Tier.Bin V K) (R : V → Prop) (order : List V)
    (d : ℕ) (x : Store V K) (X : Matrix V V K) : Prop where
  order_ok : order.Perm v.indices
  alt : Alt X
  mask : x.B = Tier.Sectional.remainder x.m X
  depth : ∀ i, R i → Canopy.Deep Y order d (Canopy.cut x.m i) (x.m i) (x.nodes (x.m i)) X

theorem boot_ok (h : 0 < b) (u₀ : Axis (H V)) (p : Loaded v Y R order d x X)
    (e : Entry P Y R t c θ x L n 0) :
    let a := boot v u₀ t x X
    Vehicle P Y R t c θ x L b order 0 d (display x t) ∅ x a.value ∧
    a.cost ≤ 1200*(v.len+1)^2 ∧
    capital b (display x t) x t c a.value ≤ coefficient v.len b * (v.len+1)^2 := by
  let τ := Carry.start v X
  let j := Reporter.setup u₀ x.m x.q (τ.value.now x.m) t
  obtain ⟨q,r,w,l,g⟩ := Carry.start_ok v h 0 (fun i => e.cache.fixed i trivial) p.alt
  have m : x.B = Tier.Sectional.remainder x.m (τ.value.read x.m) := by rw [r,p.mask]
  have a := e.cache.active e.active
  have y := Total.start (Reporter.serves t (q.current m)) a.base (Reporter.distinct p.order_ok)
  obtain ⟨z,f⟩ := Reporter.setup_ok u₀ x.m x.q (τ.value.now x.m) t
  obtain ⟨i,o⟩ := blank_ok u₀ j.value
  refine ⟨⟨⟨rfl,q,m,?_,⟨y,by simp [Watch.Marked]⟩⟩,l,L,?_⟩,?_,
    first_day v _ _ _ (Reporter.view x.m x.q (τ.value.now x.m) t) b⟩
  · intro i h _
    change Canopy.Deep _ _ _ _ _ _ (τ.value.read x.m)
    rw [r]; exact p.depth i h
  · change Trek P Y R t c θ x L 0 x L (τ.value.operator x.m)
    rw [w]; exact .zero
  have ul : u₀.len = v.len+v.len := by rw [u₀.length_eq,v.length_eq]; simp [H]
  rw [ul] at o f
  change τ.cost + j.cost + (blank u₀ j.value).cost + 40 ≤ _
  change τ.cost ≤ 650*(v.len+1)^2 at g
  change j.cost ≤ _ at f
  ring_nf at g ⊢
  omega

end Ride

end
end FastLDMI.Gliding
