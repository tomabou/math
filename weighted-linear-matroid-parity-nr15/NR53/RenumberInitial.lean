import NR53.RenumberEngine
import NR53.RelayOrder

/-! Initial prices are permuted by one scalar table pass. The plan is unchanged since the radius is invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Renumber
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {Q V : Axis} {σ : Mem ℕ} {B : Grid F} {A : I → Drive F}
  {Y : I → X} {J : Jump} {v : Held.Frame F} {g : Routing} {S : I → Mem ℕ}

def reindex (σ : Mem ℕ) (a : Initial) : Initial :=
  (a.1,a.2.1,tab 0 a.1.2.1 (fun i => a.2.2 (σ i)))

theorem radius_le {q : Mem ℤ} {v : ℤ} (e : 0 ≤ v) (r : ∀ i < n, |q i| ≤ v) :
    radius q n ≤ v := by
  induction n with
  | zero => exact e
  | succ n ih =>
    exact max_le (ih fun i h => r i (Nat.lt_succ_of_lt h)) (r n (Nat.lt_succ_self n))

variable {A₀ : Initial}

theorem Order.radius_eq (q : Order (boot A₀).1 σ) :
    radius (reindex σ A₀).2.2 A₀.1.2.1 = radius A₀.2.2 A₀.1.2.1 := by
  apply le_antisymm
  · apply radius_le rad_pos
    intro i l
    simp only [reindex,tab_in _ _ l]
    exact rad_bound (q.into i l)
  apply radius_le rad_pos
  intro i l
  obtain ⟨j,z,rfl⟩ := q.onto i l
  have t : j < A₀.1.2.1 := z
  have a := rad_bound (p₀:=(reindex σ A₀).2.2) t
  simpa only [reindex,tab_in _ _ t] using a

theorem Order.plan (q : Order (boot A₀).1 σ) :
    (boot (reindex σ A₀)).1 = (boot A₀).1 := by
  change design A₀.1.1 A₀.1.2.1 (bound _ _ _ (reindex σ A₀).2) =
    design A₀.1.1 A₀.1.2.1 (bound _ _ _ A₀.2)
  simp only [bound,show (reindex σ A₀).1 = A₀.1 from rfl,show (reindex σ A₀).2.1 = A₀.2.1 from rfl,q.radius_eq]

theorem fresh_prices (A₀ : Initial) (σ : Mem ℕ) :
    Relay.Same (boot A₀).1 (Relay.fresh (reindex σ A₀)).price
      (axisAt σ (Relay.fresh A₀).price) := by
  intro b i l
  cases b
  · change i < A₀.1.2.1 at l
    exact tab_in 0 (fun i => A₀.2.2 (σ i)) l
  rfl

end NR53.Alarm.Renumber
