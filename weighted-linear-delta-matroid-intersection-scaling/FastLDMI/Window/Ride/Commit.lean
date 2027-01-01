import FastLDMI.Window.Ride.Rate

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

def commit (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (y₀ : Cab V K) (j : ResultOf V K) (u : ℤ) :=
  let f := Motor.work v mate y₀.top j.answer u (y₀.ledger.now y₀.top.m)
  let a := Carry.deposit v β h y₀.ledger y₀.top.m j.answer f.value
  let g := board v u₀ r t y₀ j f.value a.value
  (⟨g.value,f.cost+a.cost+g.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Cab V K))

def capital (b : ℕ) (E : Data (H V) K) (x : Store V K)
    (t : Finset V) (c : ℤ) (y : Cab V K) := fund E y.doc x t c (Reporter.tariff b)

def spent (n b r : ℕ) (y : Cab V K) := y.ledger.spent n b r

structure Passage (b d : ℕ) (mate : V → V) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (order : List V) (x : Store V K) (D : Decision V K) (u : ℤ)
    (y₀ y₁ : Cab V K) : Prop where
  ready : Ready b Y R t order d (move mate x D u)
    (display (stage mate x D u) t) (Gain.full D) y₁
  changed : Carry.Updated b mate x D u y₀.ledger y₁.ledger

theorem commit_ok (cfg : Batched.Batch β ε γ N v.len b) (u₀ : Axis (H V))
    (l : order.Perm v.indices) (p : Ready b Y R t order (d+1) x E F y₀)
    (z : Predicted o E y₀.doc (Reporter.rank order) (Reporter.tariff b) s J₀)
    (w : Departure x t s P Y L J₀.value.answer u c θ)
    (r : ProperMotion P x t J₀.value.answer)
    (i : ∀ j, ¬ R j → J₀.value.answer.mode j = .off) :
    let D := J₀.value.answer
    let y := move P.mate x D u
    let e := display (stage P.mate x D u) t
    let j := commit v u₀ β cfg.pos P.mate (Reporter.rank order) t y₀ J₀.value u
    let k := Session.rate γ ε N
    Passage b d P.mate Y R t order x D u y₀ j.value ∧
      J₀.cost + j.cost + capital b e y t (c-u) j.value + spent v.len b k y₀ + 40 ≤
        capital b E x t c y₀ + spent v.len b k j.value +
          coefficient v.len b * (v.len+1+Gain.work v.len x y D) := by
  have m := z.marks p.promises.marked w
  obtain ⟨e,g⟩ := Motor.work_ok v J₀.value.answer u p.probes (Conform.Skin.init w.motion.old)
  obtain ⟨a,h⟩ := Carry.deposit_ok cfg w.motion m p.paid
  obtain ⟨f,t₀⟩ := board_ok u₀ l z w r (p.supply m i) a
  have q := budget v b w.motion
  dsimp only [commit,steps,List.length_cons,List.length_nil]
  rw [p.top,show (plate x).m = x.m from rfl,e]
  refine ⟨⟨f,a⟩,?_⟩
  dsimp only [spent,capital]
  rw [show ∀ a b c d e f g h,
    (board (K:=K) (V:=V) a b c d e f g h).value.ledger = h from fun _ _ _ _ _ _ _ _ => rfl]
  omega

end Ride

end
end FastLDMI.Gliding
