import FastLDMI.Tier.Rewrite.Virtual
import FastLDMI.Tier.Rewrite.Coordinate
import FastLDMI.Tier.Rewrite.Point
import FastLDMI.Tier.Inventory.Hold

/-! # Updating exactly the still folded components of a cut -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}

variable {D₀ : Finset V} {B₀ : Matrix V V K}
  {policy : Policy} {n₀ n₁ : ℕ} {R : Matrix V V K}


def layer (z : Traverse.State V K) (θ : V → V) (B : Matrix V V K) :
    Batch.Deck V K :=
  ⟨z.m,frontier z,z.nodes,fun _ => z.bank,z.q,θ,B⟩

def Large (z : Traverse.State V K) (m : ℕ) :=
  ∀ h ∈ frontier z, m ≤ Inventory.size (z.part h)

theorem inventory (g : Valid policy z n₀ n₁) (w : Choice z D θ)
    (v : Large z policy.threshold) (B : Matrix V V K) :
    Inventory.Ready policy.threshold (layer z θ B) z.bank := by
  refine ⟨?_,fun _ => Batch.SameBank.refl _ _,?_,v,fun i h => w.within i
    ((mem_frontier ..).mp h).1⟩
  · intro i j n
    obtain ⟨_,_,u⟩ := g.real i
    exact (show z.m j = z.m i from u.inside (i:=i) rfl n).symm
  intro h y
  obtain ⟨t,d⟩ := (mem_frontier ..).mp y
  obtain ⟨P,M,u⟩ := g.stored t
  change ∃ P M l f B c, Stored P z.bank (z.part h) h z.q M (z.nodes h) ∧
    z.nodes h = .fork l f B c
  cases a : z.nodes h <;> rw [a] at d u <;> first
    | contradiction
    | exact ⟨_,_,_,_,_,_,u,rfl⟩

variable [DecidableEq K]

def bin (d : Axis V) (z : Traverse.State V K) (θ : V → V) (B : Matrix V V K) :=
  (Inventory.renew d (layer z θ B)).val.1

def held (d : Axis V) (z : Traverse.State V K) (θ : V → V) (B : Matrix V V K) :=
  (Inventory.renew d (layer z θ B)).val.2

theorem paid (d : Axis V) (g : Valid policy z n₀ n₁) (w : Choice z D θ)
    (v : Large z policy.threshold) (B : Matrix V V K)
    (n : Fintype.card V ≤ policy.threshold^2) (p : 0 < policy.threshold) :
    ∃ c t, Inventory.Account policy.threshold (bin d z θ B) All c t ∧
      c ≤ n₀+2*policy.threshold ∧ t ≤ n₁+(Fintype.card V)^2 :=
  Inventory.renew_account d (inventory g w v B) g.budget n p

theorem free (d : Axis V) (z : Traverse.State V K) (θ : V → V) (B : Matrix V V K)
    (w : ¬folded (z.nodes h)) (t : ∀ i, z.part h i → z.bank.owner i = none) :
    ∀ i, z.part h i → (bin d z θ B).owner i = none :=
  (Inventory.passive (x:=layer z θ B) d
    (h:=h) (fun c => w ((mem_frontier ..).mp c).2)).free.mpr t

theorem hold (d : Axis V) (g : Boundary S (z.part h) P z.q p M N 0 B D)
    (a : Choice z D θ) (s : z.m h = h) (p₀ : S.pick = physical z D)
    (y : ∀ i, z.part h i → ¬S.book.visible i)
    (w : z.nodes h = .fork l f x c)
    (e : Stored P z.bank (z.part h) h z.q M (z.nodes h)) :
    Back S (z.part h) P z.q (bin d z θ B) (θ h) p N ((held d z θ B) (θ h)) := by
  have t : folded (z.nodes h) := by rw [w]; trivial
  have r := (mem_frontier z h).mpr ⟨s,t⟩
  have n (i : V) (m : z.part h i) : i ∉ S.pick := by
    rw [p₀,mem_physical,show z.m i = h from m]
    exact fun u => u.2 t
  obtain ⟨o,z₀⟩ := deferred (G:=layer z θ B) (h:=h) d g (a.within h s)
    (a.hub h s t) n y r w e
  have k := Inventory.active (x:=layer z θ B) (h:=h) d r
  rw [held,Inventory.renew_val]
  exact ⟨o,z₀.together,z₀.balance,k.stored z₀.stored⟩

end
end FastLDMI.Tier.Rewrite
