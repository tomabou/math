import FastLDMI.Window.Patch.Expired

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

theorem preserves (t : D.mode i ≠ .full) :
    (compose P.mate x D u).m i = x.m i ∧
    clan (compose P.mate x D u).m i = clan x.m i := by
  refine ⟨if_neg t,?_⟩
  ext j
  change rename x D j = rename x D i ↔ _
  rw [z₀.rename_iff]
  obtain ⟨_,_,q⟩ := z₀.plan
  exact ⟨fun s => (q.shape.single s.symm t).symm,refine z₀⟩

theorem released (t : Arbor.below (compose P.mate x D u) i = some (y,f)) :
    let e := move P.mate x D u
    e.m i = y.m i ∧
    clan e.m i = Arbor.region (clan x.m i) y.m (y.m i) ∧
    e.nodes (e.m i) = y.nodes (y.m i) := by
  obtain ⟨p,_⟩ := opening z₀ t
  have r := (preserves z₀ (i:=i) (by rw [p];decide)).2
  refine ⟨Tier.Pending.scatter_on t rfl,?_,?_⟩
  · rw [← r]; exact (pending z₀).released_region t
  change recover _ (scatter _ _) = _
  rw [recover,below_eq ((pending z₀).same i),t]
  exact congrArg y.nodes (Tier.Pending.scatter_on t rfl)

theorem unchanged (t : D.mode i = .off) :
    let e := move P.mate x D u
    e.m i = x.m i ∧ clan e.m i = clan x.m i ∧
    e.nodes (e.m i) = x.nodes (x.m i) := by
  obtain ⟨a,r,s⟩ := live (pending z₀) (closed_off z₀ t)
  obtain ⟨v,q⟩ := preserves z₀ (i:=i) (by rw [t];decide)
  refine ⟨a.trans v,r.trans q,s.trans ?_⟩
  change node _ _ _ _ (rename x D i) = _
  simp only [node,ends z₀,t]
  exact congrArg x.nodes v

theorem level (s : ∀ i, Before n Y R x i d)
    (inactive : ∀ i, ¬ R i → D.mode i = .off) (i : V) :
    Before n Y R (move P.mate x D u) i (d+1) := by
  refine ⟨?_,?_⟩
  · cases t : Arbor.below (compose P.mate x D u) i with
    | none =>
      obtain ⟨a,r,v⟩ := live (pending z₀) t
      unfold move
      rw [r,v,a]
      exact prepare z₀ (fun i => (s i).loose) _ (z₀.fixed i)
    | some v =>
      obtain ⟨y,f⟩ := v
      obtain ⟨-,e,w⟩ := opening z₀ t
      obtain ⟨a,r,v⟩ := released z₀ t
      rw [r,v,a]
      have g := (s i).loose.raise
      rw [e] at g
      exact (g.cut w i rfl).raise
  intro y
  obtain ⟨a,r,v⟩ := unchanged z₀ (inactive _ y)
  rw [r,v,a]
  exact (s i).still y

end Patch

end
end FastLDMI.Gliding
