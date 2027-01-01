import FastLDMI.Tier.Rewrite.Orient

/-! # A terminal stays outside every positive branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}

variable {θ : V → V} {u₀ : Store V K}


def Alone (y : Traverse.State V K) (i : V) := y.m i = i ∧ y.nodes i = .point

theorem point_old (c : Cache P Y All u M) (s : P.mate i = i) :
    Alone (beginFrom u Y) i := by
  have t := c.single trivial s
  have w := c.stored i trivial
  rw [t] at w
  refine ⟨t,?_⟩
  change u.nodes i = .point
  cases a : u.nodes i with
  | point => rfl
  | pair =>
    rw [a] at w
    cases w with | pair _ f => exact (f.ne s.symm).elim
  | fork =>
    rw [a] at w
    cases w with
    | fork b _ => exact (b.ordinary i b.center s).elim
    | held b _ => exact (b.ordinary i b.center s).elim

theorem nontrivial {y y' : Traverse.State V K} {s : Traverse.Entry V K}
    (a : Route.Step policy y s y') (b : Alone y' i) : i ∉ s.item.scope := by
  have t : folded (y'.nodes s.item.hub) := by
    cases a with
    | @openAt z h _ _ _ _ g =>
      cases g.disk with
      | ordinary p _ | packet p _ _ =>
        change folded (y'.nodes h)
        rw [p]; trivial
  intro n
  have e : i = s.item.hub := b.1.symm.trans ((a.scope _).mp n)
  rw [←e,b.2] at t; exact t

theorem alone (w : Alone (z.stage k) i) (d : j₀ ≤ k) :
    Alone (z.stage j₀) i ∧ (z.stage j₀).q i = (z.stage k).q i := by
  induction d using Nat.decreasingInduction with
  | self => exact ⟨w,rfl⟩
  | of_succ n h ih =>
    have y := z.step ⟨n,h⟩
    obtain ⟨a,b,c⟩ := y.outside (nontrivial y ih.1)
    exact ⟨⟨a.trans ih.1.1,c.trans ih.1.2⟩,b.trans ih.2⟩

theorem actual (w : Alone (z.stage k) i) (D : Finset V) :
    i ∈ physical (z.stage 0) D ↔ i ∈ D := by
  obtain ⟨⟨a,b⟩,_⟩ := alone w (Nat.zero_le k)
  simp [a,b,folded]

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h

theorem single_value (w : Alone (z.stage k) i) (d : j₀ ≤ k) :
    value z e T v j₀ i = flipPrice (z.stage k).q (pull e T) i := by
  induction j₀ with
  | zero => simp [start_price,flipPrice,(alone w (Nat.zero_le k)).2]
  | succ j ih =>
    let α : Fin k := ⟨j,d⟩
    have t := nontrivial (z.step α) (alone w α.isLt).1
    exact (away h α (mt (area_scope ..).mp t)).trans (ih α.isLt.le)


end Live

end
end FastLDMI.Tier.Rewrite
