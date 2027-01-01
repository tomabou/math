import FastLDMI.Balance.Split

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Balance
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}

open Meter
variable {p₀ : V} {w₀ : Answer V K} {X : V → Twig V K} {Y₃ : V → Matrix V V K}


def net (M R : ℕ) (D C : Finset V) (x y : Store V K) : ℤ :=
  4 * (value M (M^2) R C x - value M (M^2) R C y) + reserve M D C x + reserve M D C y

theorem gain (z : Shift C (top M C x) (top M C y) 0) (R : ℕ) :
    value M (M^2) R C y ≤ value M (M^2) R C x := by
  have w := credit_nonneg (M^2) R le_rfl z
  unfold credit at w
  simpa [sub_nonneg] using w

theorem funded (z : Shift C (top M C x) (top M C y) 0) (R : ℕ) (D : Finset V) :
    0 ≤ net M R D C x y := by
  have := gain z R
  unfold net
  omega

theorem net_small (t : C.card ≤ M) (R : ℕ) (x y : Store V K) (D : Finset V) :
    net M R D C x y = 0 := by
  simp [net,value_small t,reserve,coin_small t]

theorem sum_net {F' : V → Store V K} (v : Parts C μ x F) (w : Parts C μ y F')
    (M R : ℕ) (D : Finset V) :
    (∑ i ∈ sons C μ, net M R D (part C μ i) (F i) (F' i)) = net M R D C x y := by
  unfold net
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,v.values,w.values,
    ← Nat.cast_sum,← Nat.cast_sum,v.reserves,w.reserves]

def expend (M R : ℕ) (D C : Finset V) (x y : Store V K) (l : ℤ) : ℤ :=
  4 * Meter.released M (M^2) R C x y l + reserve M D C y - reserve M D C x

def cutCost (M : ℕ) (D C : Finset V) (x y : Store V K) : ℤ :=
  (reserve M D C x:ℤ) - reserve M D C y

theorem fork_net (d : Branch P (inside C) h q L l f x.toBed B) (s : M < C.card)
    (R : ℕ) (D : Finset V) (x₀ y : Store V K) :
    net M R D C (crown h q l f x) y =
    net M R D C x x₀ + cutCost M D C (crown h q l f x) x + expend M R D C x₀ y l := by
  unfold net cutCost expend
  rw [value_lift s d.positive (lift d)]
  unfold Meter.released credit value
  omega

open Hunt.Code

theorem used (M R a : ℕ) (D C : Finset V) (μ : V → V) (j : V)
    (x y : Store V K) (l : ℤ) :
    Meter.cost M (M^2) R C x y l + Brook.bill M R a D C μ j x y l =
    (2*((M^2:ℕ):ℤ)+1)*l + expend M R D C x y l +
    pairs x.m C - pairs y.m C + (share M a:ℤ)*splitFee μ j C x y l := by
  unfold Meter.cost Meter.work Brook.bill Current.dues Stash.terms Stash.surplus expend Meter.released
  change _ = (2*((M^2:ℕ):ℤ)+1)*l + _ +
    ↑(pairs (top M C x).m C) - ↑(pairs (top M C y).m C) + _
  ring


end
end FastLDMI.Balance
