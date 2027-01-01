import FastLDMI.Tier.Install.Own

/-! # The residual depth bound in the rebuilt leaves -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


def Horizon (z : Route.Locus policy F) (Y : Bin V K) (t : ℤ)
    (j : ℕ) (u : Store V K) :=
  ∀ i, Guard Y (Rewrite.cell (z.stage j) i) (u.m i) (u.nodes (u.m i))
    (t - (z.stage j).depth i)

def Reserve (x : Traverse.State V K) (t : ℤ) :=
  ∀ (h : V) (l : ℤ) (f : V → K) (B : Bed V K) (c : V → Twig V K),
    x.m h = h → x.nodes h = .fork l f B c → t < x.depth h + l

theorem reserve (w : Stop policy x) (a : Rewrite.Large x policy.threshold)
    (h : policy.within t) : Reserve x t := by
  intro i l f B c s o
  have k := (mem_frontier ..).mpr ⟨s,show folded (x.nodes i) by rw [o]; trivial⟩
  obtain ⟨r,b,g⟩ := w.cross ((Traverse.mem_boundary).mpr ⟨s,a _ k,l,f,B,c,o⟩) o
  exact lt_of_le_of_lt (h r b) g

variable [DecidableEq K]

theorem free_room (r : Axis V) (a : Choice x D θ)
    (o : Reserve x t) (g : Traverse.Valid policy x n b₀) (B : Matrix V V K)
    (f : V → V) (i : V) :
    Guard (bin r x θ B) (Rewrite.cell x i) (θ (x.m i))
      (leaves f D x B (held r x θ B) (θ (x.m i))) (t - x.depth i) := by
  have h := g.fixed i
  rw [leaves,a.within _ h]
  cases v : x.nodes (x.m i) with
  | point | pair => trivial
  | fork l s b c =>
    have d : x.m i ∈ frontier x := (mem_frontier ..).mpr ⟨h,by rw [v]; trivial⟩
    obtain ⟨P,M,y⟩ := g.real i
    have p : t - x.depth i < l := by
      have := o _ _ _ _ _ h v
      rw [g.equal _ _ h] at this
      omega
    have m := Batch.rollup_guard (x:=layer x θ B) r d v y (a.within _ h) p
    have k := Inventory.active (x:=layer x θ B) r d
    rw [replacement,held,Inventory.renew_val]
    exact k.guard m

theorem horizon (r : Axis V) (a : Choice (z.stage 0) D θ)
    (o : Reserve (z.stage 0) t) (e : V ≃ Fin m) (v : Reform.Archive K k m)
    (f : V → V) :
    Horizon z (bin r (z.stage 0) θ (incoming e v)) t 0
      (launch r f (z.stage 0) e v D θ) := by
  obtain ⟨_,_,g⟩ := z.valid 0
  exact free_room r a o g _ f


end
end FastLDMI.Tier.Install
