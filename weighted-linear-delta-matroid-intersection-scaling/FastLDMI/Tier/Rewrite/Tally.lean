import FastLDMI.Tier.Rewrite.Arrange

/-! # Conservation through opening a packet and changing a centre -/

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

variable {d : Disk V K} {p' q' : V → ℤ}
open Polar.Frontier

def Fair (C : V → Prop) (P : Book V K) (p : V → ℤ) (Q : Book V K) (q : V → ℤ) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V}, Span C a →
    (∑ i, tally P.offset p (a i)) = ∑ i, tally Q.offset q (a i)

omit [Fintype V]

theorem fair_file (g : File P Q Y C h q M l d A N) :
    Fair C P d.base Q d.low.q := by
  intro U _ _ a s
  obtain ⟨j,b⟩ := s.fill _ g.linked.start
  obtain ⟨k,c⟩ := s.fill _ g.center
  have v := g.linked.sum s b c
  have w := Installed.flip g.linked s b c
  have z : (∑ i, d.base (a i)) =
      (∑ i, d.low.q (a i)) - 2*(d.pack a j k).offset (d.low.q ∘ a) := by
    change ∑ i, (d.base ∘ a) i = _
    rw [w,flip_sum,flip_sum]
    simp only [Packet.offset,Packet.source,Disk.pack,cost,sum_singleton,Function.comp_apply]
    ring
  simp only [tally,sum_add_distrib,← mul_sum,v,z]
  ring

theorem Balanced.fair (u : Balanced S C Q o q p') (v : Fair C P p Q q) :
    Balanced S C P o p p' := by
  intro U _ _ a s
  exact (v s).trans (u s)

theorem Balanced.grow (u : Balanced S C P o q p)
    (v : Shift C h q q' l) (g : Shift C b p p' l) (r : C h) (t : C b) :
    Balanced S C P o q' p' := by
  intro U _ _ a s
  obtain ⟨j,d⟩ := s.fill _ r
  obtain ⟨k,c⟩ := s.fill _ t
  have e : (∑ i, q' (a i)) = (∑ i, q (a i)) - shift U l := by
    change ∑ i, (q' ∘ a) i = _
    rw [v.view s d,sum_grow]; rfl
  have n : (∑ i, p' (a i)) = (∑ i, p (a i)) - shift U l := by
    change ∑ i, (p' ∘ a) i = _
    rw [g.view s c,sum_grow]; rfl
  have b := u s
  simp only [tally,sum_add_distrib,e,n] at b ⊢
  omega

end
end FastLDMI.Tier.Rewrite
