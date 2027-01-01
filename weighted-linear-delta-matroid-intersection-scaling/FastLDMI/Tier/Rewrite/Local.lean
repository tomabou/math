import FastLDMI.Tier.Rewrite.Rebook
import FastLDMI.Tier.Rewrite.Relation

/-! # Local reconstruction and gluing of disjoint offset witnesses -/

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


/-- This predicate records the executable fields (the replacement subtree,
directory, price and representative), together with the two scalar laws. -/
structure Segment (S : Selection V K) (C : V → Prop) (P : Book V K) (q : V → ℤ)
    (Y : Bin V K) (h : V) (p : V → ℤ) (M : Polar.Change V K) (y : Twig V K)
    (o : V → ℤ) : Prop where
  together : S.Together C
  balance : Balanced S C P o q p
  stored : Stored (S.updated o) Y C h p M y

def Back (S : Selection V K) (C : V → Prop) (P : Book V K) (q : V → ℤ)
    (Y : Bin V K) (h : V) (p : V → ℤ) (M : Polar.Change V K) (y : Twig V K) :=
  ∃ o, Segment S C P q Y h p M y o

omit [Fintype V]

theorem Segment.adjust (z : Segment S C P q Y h p M y o)
    (g : ∀ i, C i → o i = o' i) : Segment S C P q Y h p M y o' :=
  ⟨z.together,Balanced.congr z.balance (fun _ _ => rfl) (fun _ _ => rfl) g,
    Selection.stored z.stored g⟩

theorem Back.congr {w' : V → ℤ} (z : Back S C P q Y h p M y) (u : E = C)
    (v : ∀ i, C i → q i = w i) (r : Agrees C p w' M N) :
    Back S E P w Y h w' N y := by
  subst E
  obtain ⟨o,z⟩ := z
  exact ⟨o,z.together,Balanced.congr z.balance v (fun i t => (r.1 i t).symm) (fun _ _ => rfl),
    z.stored.congr rfl r⟩

theorem glue (z : Sheet P C x A)
    (e : ∀ i, C i → u.m (x.m i) = u.m i)
    (b : ∀ i, C i → Back S (region C x.m (x.m i)) P q Y (u.m i) p M (u.nodes (u.m i))) :
    ∃ o, ∀ i, C i → Segment S (region C x.m (x.m i)) P q Y (u.m i) p M
      (u.nodes (u.m i)) o := by
  classical
  choose! offsets v using b
  refine ⟨fun i => offsets (x.m i) i,fun i c => ?_⟩
  have t := v (x.m i) (z.internal c)
  rw [z.fixed i c,e i c] at t
  exact t.adjust (fun j d => by rw [d.2])

theorem Balanced.glue (z : Sheet P C x A)
    (u : ∀ i, C i → Balanced S (region C x.m (x.m i)) P o q p) :
    Balanced S C P o q p := by
  intro U _ _ a s
  rw [Bundle.sum (name (x.m ∘ a)),Bundle.sum (name (x.m ∘ a))
    (fun i => tally o p (a i) + 2*S.bill (a i))]
  refine sum_congr rfl ?_
  intro j _
  obtain ⟨i,_,t⟩ := mem_image.mp j.property
  have h : Balanced S (region C x.m (x.m (a i))) P o q p := u _ (s.mem i)
  rw [show x.m (a i) = j.val from t] at h
  exact h (Sheet.child s j)

end
end FastLDMI.Tier.Rewrite
