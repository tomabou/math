import FastLDMI.Window.Patch.Slack

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem refine (e : x.m i = x.m j) : D.group i = D.group j := by
  obtain ⟨_,_,s⟩ := z₀.plan
  rw [← s.shape.star i,e,s.shape.star]

theorem flat (e : D.mode i ≠ .full) {h : V} (q : D.group i = h) : ¬ Many x D h := by
  subst h
  obtain ⟨_,_,s⟩ := z₀.plan
  rintro ⟨j,w,b⟩
  exact b ((s.shape.single w.symm e).symm.trans (s.shape.single (z₀.consistent i).symm e))

theorem ends (i : V) : D.mode (rename x D i) = D.mode i :=
  z₀.same (z₀.rename_group _)

theorem weak (i : V) : Closed x.m (clan (rename x D) i) := by
  intro j a e
  unfold clan
  rw [z₀.rename_iff.mpr (refine z₀ e)]

theorem joined (h : V) : Closed x.m (Arbor.Group D h) := by
  intro i j e
  unfold Arbor.Group
  rw [refine z₀ e]

theorem prepare (q : ∀ i, Canopy.Slack n Y d (clan x.m i) (x.m i) (x.nodes (x.m i)))
    (h : V) (p : rename x D h = h) :
    Canopy.Slack n Y (d+1) (fun i => rename x D i = h) h (node P.mate x D u h) := by
  classical
  by_cases s : Many x D h
  · have w : D.mode h = .full := by
      by_contra e
      obtain ⟨j,y,b⟩ := id s
      have g : D.group h = h := by rw [← y,z₀.consistent]
      exact flat z₀ (i:=j) (by rw [z₀.same (y.trans g.symm)]; exact e) y s
    obtain ⟨a,t⟩ := z₀.root_region p w
    have v : ¬ Tier.Pinned Y (Arbor.Group D h) h :=
      (z₀.old.trim ⟨fun _ _ => trivial,fun _ _ _ _ g => (joined z₀ h g).mp⟩).separated s
    rw [t]
    simp only [node,w,if_pos s]
    refine .next v ?_
    intro i e
    change Canopy.Slack _ _ _ (Arbor.region (Arbor.Group D h) x.m (x.m i)) _ _
    rw [closed_clan (joined z₀ h) e]
    exact q i
  obtain ⟨a,t⟩ := z₀.old_region p (.inl s)
  have v := q h
  unfold clan at v
  rw [a] at v
  rw [← t]; exact retouch v s u P.mate

end Patch

end
end FastLDMI.Gliding
