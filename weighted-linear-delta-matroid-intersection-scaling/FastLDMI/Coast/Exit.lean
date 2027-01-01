import FastLDMI.Coast.Wake

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


/-- A component came from a single pair or the near side of a cut.
The far side can still contain a multi-arm child. -/
def Exit (h q : V → V) (B : Matrix V V K) (A : Site V K)
    (P : List (Site V K)) (X : Site V K) : Prop :=
  X.zone.card ≤ 2 ∨
  ∃ L M s t u f g, P = L ++ M ∧
    Lane h q B A.zone L ((s ∪ t) ∪ u) ∧
    Clean q B s ∧ Mirror h q s ∧ Calm h B t ∧ Cross B s t f g ∧
    (∀ Y ∈ M ++ [X], Y.zone ⊆ s ∧ ∀ r, ¬Y.off r → hit q B s f r) ∧
    (sees h B t g A.normal ∨ ∃ Y ∈ L, sees h B t g (B Y.pivot))

theorem Exit.direct (l : Lane h q B A.zone P (X.zone ∪ t))
    (c : Calm h B A.zone) (a : Bright h B A) (m : Mirror h q X.zone)
    (x : Bright h B X) (d : Cross B X.zone t X.normal (B X.pivot))
    (y : ∃ j ∈ t, B X.pivot j ≠ 0) :
    Exit h q B A P X := by
  have k := c.restrict l.sub (l.journey.whole c.whole)
  have r := dark_tail k x.whole d.disjoint
  have e := l.journey
  rw [union_comm] at e
  refine Or.inr ⟨P,[],X.zone,t,∅,X.normal,B X.pivot,by simp,by simpa,
    m.clean (k.restrict subset_union_left x.whole),m,r,d,?_,
    e.access c a r.whole (d.swap c.alt) ⟨_,x.mem⟩ y⟩
  intro Y n
  rw [List.nil_append,List.mem_singleton] at n
  subst Y
  exact ⟨Subset.rfl,((m.bright Subset.rfl).mp x).power⟩

theorem Exit.wall (z : Exit h q B A P X) (c : Calm h B A.zone)
    (a : Bright h B A) (l : Lane h q B A.zone P (X.zone ∪ u))
    (x : Bright h B X) (m : Mirror h q X.zone) (k : Later h B A b u) :
    Wall ((start A.normal b).process q B P) [X] := by
  rcases z with n|⟨D,M,s,t,v,f,g,rfl,w,e,j,r,p,y,z⟩
  · exact Wall.small _ (m.clean (c.restrict (subset_union_left.trans l.sub) x.whole))
      ((m.bright Subset.rfl).mp x) n
  have i : t ⊆ (s ∪ t) ∪ v := subset_union_right.trans subset_union_left
  have y₁ : t ⊆ u := by
    have y₂ : t ⊆ X.zone ∪ u := by
      apply l.march.keep (i.trans w.sub)
      intro H n
      rcases List.mem_append.mp n with n|n
      · exact (w.march.member n).2.2.mono_right i
      exact p.disjoint.mono_left (y _ (List.mem_append_left _ n)).1
    intro j n
    exact (mem_union.mp (y₂ n)).resolve_left (fun d => disjoint_left.mp p.disjoint
      ((y _ (by simp)).1 d) n)
  obtain ⟨t',b₁,b₂,b₃,f₀⟩ := w.port c a i r.whole z b
  rw [process_join]
  refine Wall.later (wall_of_ratio e (echo B t' g) (fun _ n => (y _ n).2) f₀ ?_)
    (fun H n => l.clean_site c (List.mem_append_right D n))
  intro s' n
  have b₀ : Real h ((s ∪ t) ∪ v) (s' ∪ t') :=
    ⟨(union_subset_union n.sub b₁).trans subset_union_left,
      combine r.whole p.disjoint n.sub ((j.sub n.sub).shape.mpr n.whole) b₁ b₂,
      b₃.mono subset_union_right⟩
  refine k.cut c w b₀ ((p.restrict n.sub b₁).twin (n.broken e) (r.broken b₁ b₂ b₃)) ?_
  obtain ⟨j,o⟩ := b₃
  exact not_disjoint_iff.mpr ⟨j,mem_union_right _ o,y₁ (b₁ o)⟩


end
end FastLDMI.Coast
