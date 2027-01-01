import FastLDMI.Tier.Flux.Owners

/-! # A path certificate for an axis that can be exposed before the cutoff -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Pulse Rewrite Install Traverse Sectional MM MM.Schur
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


def Path (policy : Policy) (i : V) (C : V → Prop) (u : ℤ) (t : Twig V K) : Prop :=
  match t with
  | .point | .pair .. => True
  | .fork l _ x c => (policy.threshold ≤ Inventory.size C → policy.within (u+l)) ∧
    Path policy i (region C x.m (x.m i)) (u+l) (c (x.m i))

def Readable (policy : Policy) (x : Traverse.State V K) (i : V) :=
  x.bank.owner i = none ∧
    Path policy i (Rewrite.cell x i) (x.depth i) (x.nodes (x.m i))

def ExtendsPolicy (p q : Policy) := p.threshold = q.threshold ∧ ∀ i, p.within i → q.within i

omit [Field K] [DecidableEq V] in
theorem relax {p q : Policy} (h : ExtendsPolicy p q) {C : V → Prop} {f : Twig V K}
    (a : Path p i C l f) : Path q i C l f := by
  induction f generalizing l C with
  | point | pair => trivial
  | fork _ _ _ _ ih =>
    rw [Path] at a ⊢
    exact ⟨fun k => h.2 _ (a.1 (h.1.symm ▸ k)),ih _ a.2⟩

theorem step_read (h : Route.Step policy x w y) (b : Readable policy y i) :
    Readable policy x i := by
  cases h with
  | @openAt y j a b₀ l z v =>
    obtain ⟨p,f⟩ := b
    by_cases s : y.m i = j
    · cases v.disk with
      | packet _ pin =>
        rw [pin _ s] at p; contradiction
      | @ordinary s₀ B c u _ =>
        rw [Rewrite.cell,s,u,Path] at f
        refine ⟨?_,?_⟩
        · rw [Traverse.descend,(restored y j _).owner s]
          exact p
        have o (z : Traverse.View V K) (a : y.m (z.below.m i) = j) :
            (Traverse.descend y j l z).nodes (z.below.m i) = z.below.nodes (z.below.m i) := if_pos a
        rw [Rewrite.cell,v.inside s,new_m s,o _ (v.sub s),
          show (Traverse.descend y j l _).depth i = y.depth i+l from if_pos s]
        exact f.2
    refine ⟨?_,?_⟩
    · rw [Traverse.descend,(retained y j _).owner s]
      exact p
    have q : (Traverse.descend y j l z).nodes (y.m i) = y.nodes (y.m i) :=
      if_neg (show y.m (y.m i) ≠ j by rwa [v.valid.fixed])
    rw [Rewrite.cell,v.outside s,old_m s,q,
      show (Traverse.descend y j l z).depth i = y.depth i from if_neg s]
    exact f


end
end FastLDMI.Tier.Flux
