import FastLDMI.Window.Carry.Updated

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

open Session (Live)
variable {s s' : Live V K} {d₀ : MM.Bank} {ε α : ℝ} {N₀ : ℕ}

variable {τ τ' : Ledger V K}

def Ledger.spent (τ : Ledger V K) (n b r : ℕ) :=
  Session.total τ.s n b r - τ.s.debt n b r

theorem settled (τ : Ledger V K) (n b r : ℕ) :
    τ.spent n b r + τ.s.debt n b r = Session.total τ.s n b r := by
  apply Nat.sub_add_cancel
  unfold Session.total Live.debt Session.fare
  apply Nat.mul_le_mul_left
  rw [Nat.zero_mul,Nat.zero_add]
  apply le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_right
  rw [Live.events,List.length_append]
  omega

def deposit (v : Axis V) (d : MM.Bank) (h : 0 < b) (τ : Ledger V K) (m : V → V)
    (D : Decision V K) (a : Motor.Frames V K) :=
  let q := collect v m τ.f a
  let r := save v m τ.f D a.lost
  let e := Session.append true v d h τ.s q.value
  (⟨⟨e.value,r.value⟩,q.cost+r.cost+e.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ : Result (Ledger V K))

theorem deposit_ok (g : Batched.Batch d₀ ε α N₀ v.len b)
    (z₀ : Tier.Move P Y x L D u θ) (p : F ⊆ full D) (a : Valid b F x.m τ) :
    let y := deposit v d₀ g.pos τ x.m D (Motor.frames P.mate x D u)
    let r := Session.rate α ε N₀
    Updated b P.mate x D u τ y.value ∧
      y.cost + τ.spent v.len b r ≤
        y.value.spent v.len b r + 100*(v.len+1)*(1+Gain.events x (move P.mate x D u) D) := by
  let q := collect v x.m τ.f (Motor.frames P.mate x D u)
  obtain ⟨i,t⟩ := collect_ok z₀ v τ.f
  obtain ⟨r,w⟩ := save_ok v x.m τ.f D
  have h := Session.append_ok true g (a.good_at v) (allowed z₀ p a i v)
  let e := Session.append true v d₀ g.pos τ.s q.value
  have k := h.payment
  let f' := after x.m D τ.f
  let a' : Ledger V K := ⟨e.value,f'⟩
  have j : (deposit v d₀ g.pos τ x.m D (Motor.frames P.mate x D u)).value = a' := by
    exact congrArg (Ledger.mk e.value) r
  refine ⟨?_,?_⟩
  · rw [j]
    have w' : Session.Change true τ.s q.value v.len b (Session.rate α ε N₀) e := h
    rw [v.length_eq] at w'
    exact updated (s':=e.value) (k₁:=e.cost) z₀ p a i w'
  rw [j]
  let k₀ := Session.rate α ε N₀
  change q.cost + (save v x.m τ.f D (Motor.consumed x.m D)).cost + e.cost + 40 +
    τ.spent v.len b k₀ ≤ a'.spent v.len b k₀ + _
  change e.cost + a'.s.debt v.len b k₀ + Session.total τ.s v.len b k₀ ≤
      τ.s.debt v.len b k₀ + Session.total a'.s v.len b k₀ at k
  rw [← settled τ,← settled a'] at k
  have u : q.value.length ≤ Gain.events x (move P.mate x D u) D :=
    i.length.le.trans (Gain.registered z₀)
  change q.cost ≤ 52+v.len*24+(55+v.len*28)*q.value.length at t
  have l := Nat.mul_le_mul (show 55+v.len*28 ≤ 100*(v.len+1) by omega) u
  rw [Nat.mul_add _ 1,Nat.mul_one]
  omega

end Carry

end
end FastLDMI.Gliding
