import FastLDMI.Window.Carry.Queries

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

def start (v : Axis V) (X : Matrix V V K) :=
  let s := Session.Live.start v X
  let f := Spool.fill v fun _ => (⟨0,steps [.read,.write]⟩ : Result K)
  (⟨⟨s.value,f.value⟩,s.cost+f.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ : Result (Ledger V K))

theorem zero_mix (m : V → V) : (pending m (0:V → K)).mix = 0 := by
  ext; simp [pending,Decision.mix,Decision.rate]

theorem start_ok (v : Axis V) (h : 0 < b) (c : ℕ) (w : ∀ i, m (m i) = m i) (q : Alt X) :
    let a := start v X
    Valid b ∅ m a.value ∧ a.value.read m = X ∧ a.value.operator m = 1 ∧
      a.value.s.turns b = 0 ∧ a.cost ≤ (c+650)*(v.len+1)^2 := by
  obtain ⟨z,f,e,l,r,t⟩ := Session.Live.start_ok true v h X c
  let p := fun _ : V => (⟨0,steps [.read,.write]⟩ : Result K)
  obtain ⟨i,j⟩ := Spool.fill_ok v p (0:V → K) (n:=2) (fun _ => rfl) (fun _ => le_rfl)
  let y := Session.Live.start v X
  have k : (start v X).value = ⟨y.value,0⟩ := congrArg (Ledger.mk y.value) i
  dsimp only
  rw [k]
  refine ⟨⟨?_,e.symm ▸ q,w,?_,?_,?_⟩,?_,?_,l,?_⟩
  · rw [v.length_eq] at z;exact z
  · intro i n;exact (n rfl).elim
  · simp [y,f]
  · simp [y,f]
  · simp [Ledger.read,y,e,Decision.transformed,Decision.back,zero_mix]
  · simp [Ledger.operator,y,f,Decision.forward,zero_mix,Queue.forward]
  change y.cost + (Spool.fill v p).cost + 20 ≤ _
  change y.cost ≤ _ at t
  unfold Session.fare at t
  ring_nf at t ⊢
  omega

end Carry

end
end FastLDMI.Gliding
