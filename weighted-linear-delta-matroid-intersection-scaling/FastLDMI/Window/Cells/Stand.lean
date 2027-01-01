import FastLDMI.Window.Cells.Erase

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}

variable [Fintype U] [DecidableEq U] {e : U → V} {g : V → U} {o : Store U K}

def stand (C : Finset V) (x : Store V K) (e : U → V) (g : V → U)
    (o : Store U K) : Store V K :=
  ⟨x.toBed,fun i => if i ∈ C then twig g e (o.nodes (g i)) else x.nodes i⟩

theorem stand_view (r : Recode.Zone (· ∈ C) e g)
    (w : o.toBed = (view e g x).toBed) : view e g (stand C x e g o) = o := by
  refine congrArg₂ Store.mk w.symm ?_
  funext i
  change twig e g (if e i ∈ C then _ else _) = _
  rw [if_pos (r.mem i),r.right,twig_back r]

theorem stand_ready (r : Recode.Zone (· ∈ C) e g)
    (w : o.toBed = (view e g x).toBed)
    (q : Recode.Ready (portion e g P) All n o (L.submatrix e e))
    (u : Recode.Ready P All n x L) (a : Alt P.mat)
    (s : Sealed (· ∈ C) x) : Recode.Ready P All n (stand C x e g o) L := by
  let x' := stand C x e g o
  obtain ⟨z,z'⟩ := r.lower (fun i => (u.trim s).forest.mate) a q.forest q.normal
  have y : Holds (· ∈ C) (view g e o) x' ((L.submatrix e e).submatrix g g) L := by
    refine ⟨?_,?_,?_,fun i t => if_pos t,?_⟩
    · intro i t
      change x.m i = e (o.m (g i))
      rw [w]
      change x.m i = e (g (x.m (e (g i))))
      rw [r.back _ t,r.back _ ((s _).mpr t)]
    · intro i t
      change x.q i = o.q (g i)
      rw [w]
      change x.q i = x.q (e (g i))
      rw [r.back _ t]
    · intro i j t g₀
      change x.B i j = o.B (g i) (g j)
      rw [w]
      change x.B i j = x.B (e (g i)) (e (g j))
      rw [r.back _ t,r.back _ g₀]
    intro i j t g₀
    simp [r.back _ t,r.back _ g₀]
  have p : Recode.Ready P (· ∈ C) n x' L := y.keep ⟨z,z'⟩
  have d : Sealed (· ∈ C) x' := s
  refine ⟨⟨u.forest.toSurface,?_⟩,?_⟩
  · intro i _
    change Arbor.Real P (region All x.m (x.m i)) (x.m i) x.q L
      (if x.m i ∈ C then _ else _)
    by_cases e' : i ∈ C
    · rw [if_pos ((s i).mpr e'),←s.part.region_eq e']
      have a' := p.forest.stored i e'
      change Arbor.Real _ _ _ _ _ (if x.m i ∈ C then _ else _) at a'
      rw [if_pos ((s i).mpr e')] at a'
      exact a'
    rw [if_neg (mt (s i).mp e')]
    exact u.forest.stored i trivial
  intro i _
  change Tier.Clipped _ _ (region All x.m (x.m i)) (x.m i) (if x.m i ∈ C then _ else _)
  by_cases e' : i ∈ C
  · rw [←s.part.region_eq e']; exact p.normal i e'
  rw [if_neg (mt (s i).mp e')]
  exact u.normal i trivial

theorem stage (v₀ : Axis U) (r : Recode.Zone (· ∈ C) e g)
    (u : Recode.Ready P All n x L) (a : Alt P.mat) (s : Sealed (· ∈ C) x) :
    let z := install v₀ (view e g x)
    (∃ x', x'.toBed = x.toBed ∧ view e g x' = z.value ∧ Recode.Ready P All n x' L) ∧
    z.cost ≤ 4500*(v₀.len+1)^2 := by
  obtain ⟨p,y⟩ := r.pick (u.trim s).forest a (u.trim s).normal
  obtain ⟨d,b,t⟩ := install_ok v₀ ⟨p,y⟩
  exact ⟨⟨stand C x e g (install v₀ (view e g x)).value,rfl,stand_view r d,stand_ready r d b u a s⟩,t⟩

end Cells

end
end FastLDMI.Gliding
