import FastLDMI.Window.Watch.Predict

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Watch
open Patch Foil DTree Total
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
variable {o : Setup P Y x L t c θ} {w : ℕ} {h₀ : Index (H V)}
  {j₀ : Result (ResultOf V K)}

variable {y₀ : Clerk (H V) K × (H V → Bool)}

theorem Predicted.next (z : Predicted o E a (Reporter.rank order) (Reporter.tariff b) s j₀)
    (h₀ : Index (H V)) (l : order.Perm v.indices)
    (w : Departure x t s P Y L j₀.value.answer u c θ)
    (r : ProperMotion P x t j₀.value.answer)
    (q : Reporter.Signed (stage P.mate x j₀.value.answer u) t order y₀ b) :
    let D := j₀.value.answer
    let y := move P.mate x D u
    let e := display (stage P.mate x D u) t
    let k := Total.relay h₀ j₀.value.sheet a.clerk.now (Reporter.rank order)
      (Reporter.ceiling v.len) y₀.1 y₀.2
    let κ := Reporter.tariff b
    Promised e k.value y t (Gain.full D) (Reporter.rank order) κ ∧
    j₀.cost + k.cost + fund e k.value y t (c-u) κ ≤
      fund E a x t c κ + branch (Fintype.card (H V)) κ (openings x D y) := by
  obtain ⟨s₀,g,p,k,f,t₀⟩ := z.detail
  have b₀ := Reporter.bounded l
  have d := Reporter.distinct l
  obtain ⟨m,⟨i,e,y⟩,h⟩ := f.pass (keep:=y₀.2) h₀ w b₀ d r q.accurate
  have j := w.frontier b₀ d e
  dsimp only
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Reporter.shown w.motion]
    exact m (q.compass (arrival w.motion w.valid) l _)
  · rw [y]
    exact retain w r b₀ i
  apply next_cost t₀ h
  unfold Total.effort
  rw [y]
  exact q.effort w.motion j

end Watch

end
end FastLDMI.Gliding
