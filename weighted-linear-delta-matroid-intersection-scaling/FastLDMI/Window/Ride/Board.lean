import FastLDMI.Window.Ride.Cab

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

def board (v : Axis V) (u₀ : Axis (H V)) (r : H V → ℕ) (t : Finset V)
    (y₀ : Cab V K) (j : Watch.ResultOf V K) (f : Motor.Frames V K) (τ' : Carry.Ledger V K) :=
  let c₀ := Reporter.publish v u₀ r t f τ'
  let a := Total.relay (Index.ofAxis u₀) j.sheet y₀.doc.clerk.now r (Reporter.ceiling v.len)
    c₀.value.1 c₀.value.2
  (⟨⟨f.later,τ',a.value⟩,c₀.cost+a.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Cab V K))

def draw (n b : ℕ) (x : Store V K) (D : Decision V K) (y : Store V K) :=
  330*(n+1)+Gain.fall x D y*(120*(n+1)) + 40 +
    Watch.branch (Fintype.card (H V)) (Reporter.tariff b) (openings x D y)

theorem board_ok (u₀ : Axis (H V)) (l : order.Perm v.indices)
    (z : Predicted o E y₀.doc (Reporter.rank order) (Reporter.tariff b) s J₀)
    (w : Departure x t s P Y L J₀.value.answer u c θ)
    (r : ProperMotion P x t J₀.value.answer)
    (h : Supply Y R x J₀.value.answer order d (y₀.ledger.read x.m))
    (a : Carry.Updated b P.mate x J₀.value.answer u y₀.ledger τ') :
    let D := J₀.value.answer
    let y := move P.mate x D u
    let e := display (stage P.mate x D u) t
    let j := board v u₀ (Reporter.rank order) t y₀ J₀.value (Motor.frames P.mate x D u) τ'
    let κ := Reporter.tariff b
    Ready b Y R t order d y e (Gain.full D) j.value ∧
    J₀.cost + j.cost + fund e j.value.doc y t (c-u) κ ≤
      fund E y₀.doc x t c κ + draw v.len b x D y := by
  obtain ⟨signed,p⟩ := Reporter.publish_ok u₀ l w h a
  obtain ⟨f,k⟩ := z.next (Index.ofAxis u₀) l w r signed
  refine ⟨⟨rfl,a.valid,?_,?_,f⟩,?_⟩
  · change (move P.mate x J₀.value.answer u).B = Tier.Sectional.remainder _ (τ'.read _)
    rw [a.table];exact masked w.motion h
  · intro i v n
    dsimp only [board]
    rw [a.table]
    exact advance_deep w.motion h v (Gain.mem_full.not.mp n)
  dsimp only [draw,board,steps,List.length_nil,List.length_cons]
  omega

end Ride

end
end FastLDMI.Gliding
