import FastLDMI.Window.Epoch.Gate

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Epoch
open Cruise SpanRun Ride Transit Signal Load
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} 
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

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

variable [DecidableEq K]

variable {N₁ : Polar.Change V K} {y₂ : Cab V K} {e₀ : Bool}
open Flight (Begin)

variable {d₀ : ℕ} {W : Polar.Change V K} {E₁ : Data (H V) K}

open Canopy Tier.Sectional Conform
variable {h : V} {q : V → ℤ} {C : Finset V} {p : Twig V K} {d₁ : ℕ}

open Flight (Action)
variable {a₃ : Layering.View V K} {fee : ℕ} {k₁ : ℕ}

variable {out : Output V K} {o₀ : Result (Output V K)} {u₁ : Flight.Output V K}

def terminal (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (F : Finset V) (d : ℕ) (a₃ : Layering.View V K) (y : Output V K) :=
  let z := Layering.orient v β h owner F d y.2.1
  let act := Layering.combine (Layering.combine a₃.act y.2.2) z.value.act
  (⟨(y.1,z.value.tree,act),z.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]⟩ :
      Result (Output V K))

theorem terminal_ok (cfg : Batched.Batch β ε γ N v.len b)
    (e : Gate P Y (· ∈ F) t c θ x L n u)
    (p : Layering.Exposed v P Y F n b d (Queue.cost γ ε N) x a₃ A)
    (a : Completed P Y (· ∈ F) t c θ a₃.tree (Polar.basis A*L) u out.1 κ out.2)
    (q : ∀ i, Before n Y (· ∈ F) out.2.1 i d₁) (m : d₁ ≤ b*b) :
    let z := terminal v β cfg.pos Y.owner F d₁ a₃ out
    let l := Layering.allowance v.len b (Queue.cost γ ε N)
    Finished P Y (· ∈ F) t c θ x L n u (l+κ+5+l+5) z.value ∧ z.cost ≤ l+50 := by
  obtain ⟨k,g,M,B,r,w⟩ := a
  have y : Trip P Y (· ∈ F) t (c-0) (θ-0) a₃.tree
      (Polar.basis A*L) out.1 out.2.1 M B := by simpa only [sub_zero] using r
  have v₀ := (Trip.align (Trip.zero (c:=c) (θ:=θ) (L:=L) (t:=t)) p.shape).follow y
  rw [zero_add,Matrix.mul_one] at v₀
  obtain ⟨⟨C,z⟩,m'⟩ := Layering.orient_ok cfg (v₀.beginAt e.entry).cache
    (e.closed k v₀) q m
  exact ⟨⟨k,g.imp_right (fun f => ⟨_,_,_,v₀,f⟩),Canopy.normal z.deep,
    _,_,v₀.align z.shape,(Action.join p.capsule w).join z.capsule⟩,Nat.add_le_add_right m' 50⟩

theorem final_level (v : Axis V) (e : Gate P Y R t c θ x L n u)
    (a : Completed P Y R t c θ x L u out.1 κ out.2) :
    ∀ i, Before n Y R out.2.1 i v.len := by
  obtain ⟨M,A,r,_⟩ := a.steps
  obtain ⟨d,h⟩ := loose r e.normal
  exact fun i => truncate v (r.beginAt e.entry).cache (h i)

def extend (u₁ : Flight.Output V K) : Output V K := (u₁.1,u₁.2)

theorem small (e : Gate P Y R t c θ x L n d)
    (a : Outcome P Y R t c θ x L d u₁.1 κ u₁.2) :
    Completed P Y R t c θ x L d (extend u₁).1 κ (extend u₁).2 ∧
    ∀ i, Before n Y R (extend u₁).2.1 i u₁.1 := by
  obtain ⟨k,g,M,A,r,w⟩ := a
  exact ⟨⟨Nat.cast_le.mpr k,g.imp_left (congrArg Nat.cast),M,A,embed r,w⟩,
    (r.entry e.reduce.entry).loose⟩

end Epoch

end
end FastLDMI.Gliding
