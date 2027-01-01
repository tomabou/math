import FastLDMI.Small.Entrance

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable {A₀ : V → Prop} {t : Twig V K}

def Under (r : ℕ) (s : V → Prop) (t : Twig V K) :=
  ∀ l f b a, t = .fork l f b a →
    ∀ i, s i → Tier.Clipped r .empty (region s b.m (b.m i)) (b.m i) (a (b.m i))

def Loose (r : ℕ) (x : Store V K) :=
  ∀ i, x.m i = i → Under r (fun j => x.m j = i) (x.nodes i)
def Knots (r : ℕ) (x : Store V K) :=
  ∀ i, x.m i = i → Tier.Clipped r .empty (fun j => x.m j = i) i (x.nodes i)

theorem under (z : Tier.Clipped r .empty A₀ h t) : Under r A₀ t := by
  intro l f b a w
  subst t
  cases z with
  | fork _ _ kids => exact kids
  | held _ e _ => cases e

theorem Under.short (z : Under r A₀ t) (u : ℤ) : Under r A₀ (shorter u t) := by
  cases t <;> intro l f b a w <;> cases w
  exact z _ _ _ _ rfl

theorem Under.long (z : Under r A₀ t) (u : ℤ) (R : Matrix V V K) (g : V → K) :
    Under r A₀ (Grove.prolong R g u t) := by
  cases t <;> intro l f b a w <;> cases w
  exact z _ _ _ _ rfl

theorem Under.pruned (z : Under r A₀ (x.nodes i)) :
    Under r A₀ ((Prune.trim univ x).nodes i) := by
  change Under r A₀ (Prune.record univ x i)
  rw [Prune.record,if_pos (mem_univ _)]
  generalize x.nodes i = t at *
  cases t <;> intro l f b a w <;> cases w
  exact z _ _ _ _ rfl

theorem Loose.prune (z : Loose r x) (w : Forest P All x L) :
    Knots r (Prune.trim univ x) := by
  intro i p
  change x.m i = i at p
  cases v : (Prune.trim univ x).nodes i with
  | point => exact .point
  | pair => exact .pair
  | fork l f b a =>
    have d := Prune.normal (H:=univ) (h:=i) (l:=l) (f:=f) (b:=b) (a:=a) w p v (mem_univ i)
    have y := Under.pruned (x:=x) (i:=i) (z i p) l f b a v
    refine .fork (fun n => ?_) (fun _ => d) y
    have y : (Tier.Bin.empty : Tier.Bin V K).owner i = some i := n i p
    cases y

theorem region_scene (z : Scene P C x L) (t : i ∈ C) :
    region (inside C) x.m (x.m i) = (fun j => x.m j = x.m i) := by
  ext j
  exact ⟨And.right,fun g => ⟨(z.link g).mpr t,g⟩⟩

theorem Knots.normal (z : Knots r x) (g : Scene P C x L) :
    Tier.Normal r .empty (inside C) x := by
  intro i p
  rw [region_scene g p]; exact z _ (g.forest.fixed _ trivial)

theorem toKnots (g : Scene P C x L) (z : Tier.Normal r .empty (inside C) x) :
    Knots r x := by
  intro i p
  by_cases a : i ∈ C
  · have b := z i a
    rw [region_scene g a,p] at b
    exact b
  have k := g.forest.stored i trivial
  rw [p] at k
  have y : (subproblem C P).mate i = i := if_neg a
  generalize x.nodes i = t at k ⊢
  cases k with
  | point => exact .point
  | pair w => exact (w.ne y.symm).elim
  | fork w _ => exact (w.ordinary i w.center y).elim


end
end FastLDMI.Small
