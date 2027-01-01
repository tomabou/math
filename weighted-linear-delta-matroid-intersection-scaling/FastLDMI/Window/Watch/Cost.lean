import FastLDMI.Window.Watch.Test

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
private theorem limit {u p k d n m j : ℕ}
    (a : m ≤ n) (f : u ≤ 8+(7+7)*n) (l : p ≤ setupT n)
    (x : k ≤ setupT n+j) (y : d ≤ 26+(145+4*κ)*m) :
    u+p+k+d+31 ≤ Total.fee n κ+j := by
  have z := y.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _)
  unfold Total.fee
  simp only [add_mul,mul_add,mul_one,mul_assoc,one_mul] at z ⊢
  omega

def last (n κ w : ℕ) :=
  Total.fee n κ + Cost.price κ*(6*(n+1)^2+(n+1)*w)

theorem test (v : Index V) (h : Index (H V)) (o : Current x.m x.B t x.q c)
    (j : Prepared E (display x t) r κ a) :
    let f := Total.pick v h t x.q c a r
    ((strikes f.value.2.desk h.list).value = false ↔ Stopped x.m (tight x.q x.B) t) ∧
      f.cost ≤ last (Fintype.card (H V)) κ (Total.effort E (display x t) a) := by
  obtain ⟨g,w⟩ := h.fill_spec (0:ℤ) (fun i => ⟨augmented x.q c i,7⟩)
    (augmented x.q c) (fun _ => rfl) (n := 7) (fun _ => le_rfl)
  obtain ⟨z,y⟩ := addresses_ok h (augmented x.q c)
  rw [h.length] at w y
  obtain ⟨s₀,s,b,k,_,_,u⟩ := sweep_ok h j.book o.priced z o.base.proper.facts
    j.before.archive j.compass (le_refl _) (Cost.widths _ _)
  have t₀ := u.trans (Cost.today k j.draft _)
  obtain ⟨_,d⟩ := Relay.choose_ok v j.book.now k.plays
  simp only [Total.pick,steps,List.length_cons,List.length_nil,Nat.reduceAdd]
  change (h.fill 0 (fun i => (⟨augmented x.q c i,7⟩ : Result ℤ))).value = _ at g
  rw [g]
  refine ⟨status h o.base k.closed k.plays,?_⟩
  apply le_trans (limit (by simp [H]) w y t₀ d)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (span_le _ _ _ _ _ _ _ _)) _

structure ResultOf (V K : Type) where
  answer : Decision V K
  sheet : Sheet (H V) K
  found : Bool

def audit (v : Index V) (h : Index (H V)) (t : Finset V) (q : V → ℤ)
    (c : ℤ) (a : Papers (H V) K) (r : H V → ℕ) :=
  let f := Total.pick v h t q c a r
  let z := strikes f.value.2.desk h.list
  (⟨⟨f.value.1,f.value.2,z.value⟩,f.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ :
      Result (ResultOf V K))

end Watch

end
end FastLDMI.Gliding
