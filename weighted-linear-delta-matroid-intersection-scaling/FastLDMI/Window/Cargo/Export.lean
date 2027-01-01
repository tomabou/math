import FastLDMI.Window.Cargo.Forge

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cargo
open Cruise SpanRun Ride
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

variable {π : Plate V K}

theorem price_ok (v : Axis V) (x : Store V K) (D : Decision V K) (l : ℤ) :
    (Motor.prices v (plate x) D l).value = D.next x.m x.q l ∧
    (Motor.prices v (plate x) D l).cost ≤ 7+v.len*35 :=
  ⟨rfl,Spool.array v (D.next x.m x.q l) 30⟩

theorem forge_ok (v : Axis V) (mate : V → V) (x : Store V K) (a : V → Star.Kind)
    (f : V → K) (l : ℤ) :
    let y := forge v mate (plate x) a f l
    y.value = (plate (sailing mate x a f l),Cruise.through x.m x.q f l) ∧
    y.cost ≤ 700*(v.len+1) := by
  let h := Cruise.through x.m x.q f l
  let g := instant x.m x.q f (l-1)
  obtain ⟨a₁,b₁⟩ := pairs_ok v x a f l
  obtain ⟨a₂,b₂⟩ := Motor.matrix_ok v mate x (cruise x.m a h)
  obtain ⟨a₃,b₃⟩ := Motor.normal_ok v x (cruise x.m a (lastRow x h g))
  obtain ⟨a₄,b₄⟩ := fork_ok v mate x a h g l
  obtain ⟨a₅,b₅⟩ := price_ok v x (cruise x.m a h) l
  simp only [h,g] at a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅
  simp only [forge,a₁,a₂,a₃,a₄,a₅,next_price,steps,List.length_cons,List.length_nil]
  refine ⟨?_,by omega⟩
  by_cases t : l = 0 <;> simp only [sailing,t,if_true,if_false] <;> rfl

end Cargo

end
end FastLDMI.Gliding
