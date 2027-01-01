import FastLDMI.Window.Signal.Settle

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Signal
open Cruise SpanRun Ride Flight Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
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

variable {σ : V → V} {j₀ k₀ : ℤ}

variable {o : Setup P Y x L t c θ} {s₀ : State (H V) K}
    {G : Notebook (H V) K} {p₂ : Keys (H V)} {U : Sheet (H V) K}
    {J₀ : Result (ResultOf V K)} {A₁ : Clerk (H V) K × (H V → Bool)}
    {β : MM.Bank} {ε γ : ℝ} {N : ℕ}

open Bound Cost
variable [DecidableEq K]

variable (cfg : Batched.Batch β ε γ N v.len b) (u₀ : Axis (H V))
    (l₀ : order.Perm v.indices) (p : Ready b Y R t order (d+1) x E F y₀)
    (z₂ : Predicted o E y₀.doc (Reporter.rank order) (Reporter.tariff b) s J₀)
    (w : Departure x t s P Y L J₀.value.answer u c θ)
    (r₂ : ProperMotion P x t J₀.value.answer)
    (i₀ : ∀ j, ¬ R j → J₀.value.answer.mode j = .off)
include cfg u₀ l₀ p z₂ w r₂ i₀

theorem supplement :
    let D := J₀.value.answer
    let y := move P.mate x D u
    let e := display (stage P.mate x D u) t
    let j := settle v u₀ β cfg.pos P.mate (Reporter.rank order) t y₀ J₀.value u
    Accounting E e x y t F D y₀.doc j.value.2.doc ∧
      (j.value.1 = true ↔ Quiet (stage P.mate x D u)) := by
  have m := z₂.marks p.promises.marked w
  obtain ⟨e,-⟩ := Motor.work_ok v J₀.value.answer u p.probes (Conform.Skin.init w.motion.old)
  obtain ⟨a,-⟩ := Carry.deposit_ok cfg w.motion m p.paid
  have h := boardCharge u₀ l₀ z₂ w r₂ (p.supply m i₀) a p.promises.marked
  dsimp only [settle]
  rw [p.top,show (plate x).m = x.m from rfl,e]
  refine ⟨h,?_⟩
  dsimp only [Motor.frames]
  rw [Reporter.exposed w.motion]
  exact free w.motion.pending

end Signal

end
end FastLDMI.Gliding
