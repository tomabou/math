import FastLDMI.Global.Finder.Locator

/-! # Shared-depth accounting over all descendants of a small component -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Small Tower

theorem past {w : Answer V K}
    (t : History r A P Q D C h q L τ w M) (u : D ⊆ E) (p : i ∈ C) :
    Witness D E C (tree h q τ) w.out i := by
  induction t with
  | idle d => exact .inl ⟨d,suffix ..⟩
  | @leaf C h q L R J b =>
    by_cases a : ∀ j ∈ C, j ∉ D
    · exact .inl ⟨a,suffix ..⟩
    push Not at a
    obtain ⟨j,w,z⟩ := a
    refine .inr ⟨j,w,z,?_⟩
    have y : joint (tree h q (.pair R J)) i j =
        joint (rest C h (Small.raised q P.pay Q.pay) (.pair R J)).out i j := rfl
    rw [y,sub_self]
    exact suffix ..
  | @fork C h q L M l f x S Z o N hit b fam kids e _ ih =>
    have r := source fam.old.toSurface p
    have k : i ∈ part C x.m (x.m i) := mem_part.mpr ⟨p,rfl⟩
    exact raised b hit u (across (ih _ r k) (Balance.old_piece C x _)
      (Balance.new_piece fam _) (smaller ..) k hit) (Tide.trace e) p

theorem small {w : Answer V K}
    (g : Scope r A P Q C D h q L τ)
    (c : Correct r A P Q C D h q L τ w)
    (u : D ⊆ E) (p : i ∈ C) (n : i ∉ D) :
    Loss A (quiet E (path C (tree h q τ) i)) (path C w.out i) := by
  obtain ⟨M,s,t⟩ := c
  rcases past t u p with ⟨_,b⟩|⟨j,a,m,b⟩
  · exact b.mono (Int.ofNat_nonneg _)
  classical
  let v := Span.subtype (inside C)
  have x : Rise.Repaired (Subtype.val : Subtype (inside C) → V) (inside C)
      P Q (tree h q τ) w.out L M := ⟨g.forest,s.forest,s.above v⟩
  have d := x.depth g.raise v p a (by rintro rfl; contradiction)
    (fun e => n ((g.closed _ p).mp (e.symm ▸ m)))
  rw [increase_eq _ _ v] at d
  exact b.mono ((le_abs_self _).trans (d.trans g.limit))

end Path

end
end FastLDMI.Global.Finder
