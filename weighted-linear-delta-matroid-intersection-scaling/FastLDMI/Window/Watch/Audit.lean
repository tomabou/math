import FastLDMI.Window.Watch.Cost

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
def fund (E : Data (H V) K) (a : Papers (H V) K) (x : Store V K) (t : Finset V)
    (c : ℤ) (κ : ℕ) :=
  Total.credit κ E a (augmented x.q c) +
    Cost.price κ*(12*(Fintype.card (H V)+1)*Total.effort E (display x t) a)

def base (n κ : ℕ) := Total.fee n κ + 100*(n+1)

def terminal (n κ : ℕ) := base n κ + Cost.price κ*(6*(n+1)^2)

theorem accounting (E : Data (H V) K) (x : Store V K) (t : Finset V)
    (c : ℤ) (a : Papers (H V) K) (κ : ℕ) :
    let n := Fintype.card (H V)
    last n κ (Total.effort E (display x t) a) + 60*(n+1) ≤
      fund E a x t c κ + terminal n κ := by
  unfold last terminal base fund
  dsimp only
  rw [Nat.mul_add (Cost.price κ)]
  have p := Nat.mul_le_mul_left (Cost.price κ) (Nat.mul_le_mul_right
    (Total.effort E (display x t) a)
    (show Fintype.card (H V)+1 ≤ 12*(Fintype.card (H V)+1) by omega))
  omega

structure Validated (E : Data (H V) K) (a : Papers (H V) K) (x : Store V K)
    (t : Finset V) (c : ℤ) (r : H V → ℕ) (κ : ℕ) (u : Result (ResultOf V K)) : Prop where
  truth : u.value.found = false ↔ Stopped x.m (tight x.q x.B) t
  limit : u.cost ≤ fund E a x t c κ + terminal (Fintype.card (H V)) κ
  scan : ∀ {P Y L θ} (o : Setup P Y x L t c θ), ∃ s₀ s g p k,
    Forecast o E a r κ s₀ s g p u.value.answer u.value.sheet k ∧
      u.cost ≤ k + 60*(Fintype.card (H V)+1)

theorem audit_ok (v : Index V) (h : Index (H V)) (o : Current x.m x.B t x.q c)
    (j : Prepared E (display x t) r κ a) :
    Validated E a x t c r κ (audit v h t x.q c a r) := by
  let y := audit v h t x.q c a r
  let w := Total.pick v h t x.q c a r
  obtain ⟨m,b⟩ := test v h o j
  have k : y.cost ≤ w.cost + 60*(Fintype.card (H V)+1) := by
    have e := (strikes_ok w.value.2.desk h.list).2
    rw [← Index.len,h.length] at e
    change w.cost + (strikes w.value.2.desk h.list).cost + 20 ≤ _
    omega
  refine ⟨m,k.trans ((Nat.add_le_add_right b _).trans (accounting _ _ _ _ _ _)),?_⟩
  intro P Y L θ q
  obtain ⟨s₀,s,g,p,i⟩ := pick_ok v h q j
  exact ⟨s₀,s,g,p,_,i,k⟩

end Watch

end
end FastLDMI.Gliding
