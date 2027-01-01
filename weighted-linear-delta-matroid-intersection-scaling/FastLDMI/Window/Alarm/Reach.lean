import FastLDMI.Window.Alarm.Crossing

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Alarm
open Cruise SpanRun Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}

variable {a : V → Star.Kind} {l : ℤ} {f₀ g₀ k₀ : V → K}
  {ρ : V → V → Result K} {π : Plate V K}

variable {d₀ : V → ℤ} {e₀ : V × V}

theorem collision (e : Flow x.m a t x.q c) (u₁ : 0 ≤ l) :
    hit x.m a (prices x.m a x.q l) j i ↔
    (i,j) ∈ grid x a ∧ time x.m a x.q i j = l := by
  rw [hit,mem]
  have j₀ := velocity_cases x.m a j
  constructor
  · rintro ⟨h₀,g₀,b₀⟩
    simp only [prices,g₀,mul_neg_one] at b₀
    rcases j₀ with q|q|q
    · simp only [q,mul_neg_one] at b₀
      rw [time,if_pos q];omega
    · simp only [q,mul_zero] at b₀
      rw [time,if_neg (by omega)];omega
    omega
  rintro ⟨h,v₁⟩
  obtain ⟨g₀,h₀,q⟩ := h
  refine ⟨h₀,g₀,?_⟩
  simp only [prices,g₀,mul_neg_one]
  rcases j₀ with w|w|w
  · have k₀ := even e (mem.mpr ⟨g₀,h₀,q⟩) w
    rw [w,mul_neg_one]
    omega
  · rw [time,if_neg (by omega)] at v₁
    rw [w,mul_zero]
    omega
  omega

def passed (x : Store V K) (a : V → Star.Kind) (l : ℤ) :=
  Tourney.visited (weigh x.m a x.q) (grid x a) l

theorem reaches (r₁ : Flow x.m a t x.q c) (p : (i,j) ∈ passed x a l) :
    prices x.m a x.q l i + prices x.m a x.q l j ≤ 0 := by
  obtain ⟨a₁,u⟩ := mem_filter.mp p
  change time x.m a x.q i j ≤ l at u
  obtain ⟨h,g,-⟩ := mem.mp a₁
  simp only [prices,h,mul_neg_one]
  rcases velocity_cases x.m a j with e|e|e
  · have := even r₁ a₁ e
    rw [e,mul_neg_one]
    omega
  · rw [time,if_neg (by omega)] at u
    rw [e,mul_zero]
    omega
  omega

end Alarm

end
end FastLDMI.Gliding
