import FastLDMI.Window.Carry.Material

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

def issue (v : Axis V) (D : Decision V K) (c : Session.Capsule V K) (X : Matrix V V K) :=
  c X >>= right v D

def finish (v : Axis V) (d : MM.Bank) (h : 0 < b) (τ : Ledger V K) (m : V → V) :=
  let y := Session.discharge true v d h τ.s
  let u := material v (pending m τ.f) y.value.1
  (⟨(u.val,issue v (pending m τ.f) y.value.2),y.cost+u.time+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ :
      Result (Matrix V V K × Session.Capsule V K))

theorem tariff (n b c : ℕ) (p : 0 < b) :
    32*(c+600)*(n+1)^2*b+Session.fare n b (c+600) 1 0 +
      100*(n+1)^2+40 ≤ 34*((c+600)*(n+1)^2*b) := by
  have t : (c+600)*(n+1)^2 ≤ (c+600)*(n+1)^2*b := Nat.le_mul_of_pos_right _ p
  have k : 600*(n+1)^2 ≤ (c+600)*(n+1)^2 := Nat.mul_le_mul_right _ (by omega)
  have i : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  rw [show Session.fare n b (c+600) 1 0 = (c+600)*(n+1)^2 by unfold Session.fare;ring,
    show 32*(c+600)*(n+1)^2*b = 32*((c+600)*(n+1)^2*b) by ring]
  omega

theorem finish_ok (g : Batched.Batch d₀ ε α N₀ v.len b)
    (a : Valid b F m τ) (h : τ.s.turns b ≤ b*b) :
    let w := finish v d₀ g.pos τ m
    let r := Session.rate α ε N₀
    w.value.1 = τ.read m ∧
    w.cost + τ.spent v.len b r ≤ 34*(r*(v.len+1)^2*b) ∧
    ∀ X, (w.value.2 X).Ensures (· = X * (τ.operator m)⁻¹) (34*(r*(v.len+1)^2*b)) := by
  let r := Session.rate α ε N₀
  let y := Session.discharge true v d₀ g.pos τ.s
  obtain ⟨e,t,w⟩ := Session.discharge_ok true g (a.good_at v) h (a.short v)
  obtain ⟨u,q⟩ := material_ok v (pending m τ.f) y.value.1
  have k : Session.total τ.s v.len b r ≤ 32*r*(v.len+1)^2*b :=
    Session.total_bound (a.good_at v) h g.width (a.short v) r
  have p : 32*r*(v.len+1)^2*b+Session.fare v.len b r 1 0 +
      100*(v.len+1)^2+40 ≤ 34*(r*(v.len+1)^2*b) := tariff _ _ _ g.pos
  refine ⟨?_,?_,?_⟩
  · exact u.trans (congrArg (pending m τ.f).transformed e)
  · change y.cost+(material v (pending m τ.f) y.value.1).time+30 + τ.spent v.len b r ≤ _
    change y.cost ≤ τ.s.debt v.len b r + Session.fare v.len b r 1 0 at t
    rw [← settled τ] at k
    apply le_trans _ p
    omega
  intro X
  obtain ⟨v₁,t₁⟩ := w X
  obtain ⟨v₂,t₂⟩ := right_ok v (pending m τ.f) (y.value.2 X).val
  change (y.value.2 X).time ≤ 4+32*r*(v.len+1)^2*b at t₁
  change (y.value.2 X).val = _ at v₁
  change (issue v (pending m τ.f) y.value.2 X).Ensures _ _
  unfold issue
  constructor
  · rw [Pulse.bind_val,v₂,v₁,Ledger.operator,Matrix.mul_inv_rev,a.cohere.inv,Matrix.mul_assoc]
  rw [Pulse.bind_time]
  apply le_trans _ p
  omega

end Carry

end
end FastLDMI.Gliding
