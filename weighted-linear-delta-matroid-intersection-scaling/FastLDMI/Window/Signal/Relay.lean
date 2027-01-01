import FastLDMI.Window.Signal.Tally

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

theorem relayCharge (p : Forecast o E a₁ r (Reporter.tariff b) s₀ s G p₂ D U n)
    (w : Departure x t s P Y L D u c θ)
    (u₁ : ProperMotion P x t D)
    (v₀ : ∀ i, r i < d) (v₁ : Function.Injective r)
    (h : Reporter.Signed (stage P.mate x D u) t order A₁ b)
    (m₀ : Watch.Marked E t a₁.trace F) (h₀ : Index (H V)) :
    let k := Total.relay h₀ U a₁.clerk.now r d A₁.1 A₁.2
    Accounting E (display (stage P.mate x D u) t) x (move P.mate x D u) t F D
      a₁ k.value := by
  obtain ⟨v₂,-⟩ := Relay.certify_ok h₀ (X := U) h.accurate.past v₁
    p.result.plays d p.result.closed
  simp only [Total.relay,p.prepared.book.now.hub]
  exact counted p w u₁ v₀ v₁ h v₂ m₀

theorem boardCharge (u₀ : Axis (H V)) (l : order.Perm v.indices)
    (z : Predicted o E y₀.doc (Reporter.rank order) (Reporter.tariff b) s J₀)
    (w : Departure x t s P Y L J₀.value.answer u c θ)
    (r : ProperMotion P x t J₀.value.answer)
    (h : Supply Y R x J₀.value.answer order d (y₀.ledger.read x.m))
    (a : Carry.Updated b P.mate x J₀.value.answer u y₀.ledger τ')
    (p : Watch.Marked E t y₀.doc.trace F) :
    let D := J₀.value.answer
    let y := move P.mate x D u
    let e := display (stage P.mate x D u) t
    let j := board v u₀ (Reporter.rank order) t y₀ J₀.value (Motor.frames P.mate x D u) τ'
    Accounting E e x y t F D y₀.doc j.value.doc := by
  obtain ⟨signed,-⟩ := Reporter.publish_ok u₀ l w h a
  obtain ⟨s₀,g,p₀,k,f,-⟩ := z.detail
  exact relayCharge f w r (Reporter.bounded l) (Reporter.distinct l) signed p
    (Index.ofAxis u₀)

end Signal

end
end FastLDMI.Gliding
