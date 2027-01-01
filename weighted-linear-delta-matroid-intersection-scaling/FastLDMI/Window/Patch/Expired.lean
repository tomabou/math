import FastLDMI.Window.Patch.Form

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

theorem live (a : Tier.Pending P Y z M θ) (e : below z i = none) :
    (release z).m i = z.m i ∧ clan (release z).m i = clan z.m i ∧
    (release z).nodes ((release z).m i) = z.nodes (z.m i) := by
  have m : scatter z i = z.m i := by simp [scatter,e]
  refine ⟨m,?_,?_⟩
  · ext j
    change scatter z j = scatter z i ↔ z.m j = z.m i
    by_cases t : z.m j = z.m i
    · simp [scatter,below_eq t,t,e]
    exact iff_of_false (a.apart t) t
  change recover z (scatter z i) = _
  rw [recover,below_eq (a.same i),e]
  exact congrArg z.nodes m

theorem expired (a : below z i = some (y,f)) :
    z.nodes (z.m i) = .fork 0 f y.toBed y.nodes := by
  unfold Arbor.below at a
  cases h : z.nodes (z.m i) <;> rw [h] at a
  · contradiction
  · contradiction
  rw [packet] at a
  split at a
  · obtain ⟨rfl,rfl⟩ := a
    subst_vars; rfl
  contradiction

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem closed_off (a : D.mode i = .off) :
    below (compose P.mate x D u) i = none := by
  change packet (node P.mate x D u (rename x D i)) = _
  have e := (ends z₀ i).trans a
  rw [node,e]
  have h : rename x D i = x.m i := if_neg (by rw [a];decide)
  rw [h]
  exact (z₀.old.stored i trivial).no_packet

theorem closed_full (a : D.mode i = .full) :
    below (compose P.mate x D u) i = none := by
  classical
  rw [packet_eq z₀]
  let h := rename x D i
  have p : rename x D h = h := z₀.fixed _
  have w : D.mode h = .full := (ends z₀ i).trans a
  obtain ⟨g,r⟩ := z₀.root_region p w
  change packet (Arbor.replace P.mate x D u h) = _
  simp only [Arbor.replace,w]
  split
  · exact (z₀.grow w g (by assumption)).1.no_packet
  obtain ⟨m,b⟩ := z₀.old_region p (.inl (by assumption))
  exact (z₀.lengthen w g m (b.trans r) (by assumption)).1.no_packet

theorem opening (a : below (compose P.mate x D u) i = some (y,f)) :
    D.mode i = .pin ∧ x.nodes (x.m i) = .fork u f y.toBed y.nodes ∧
    ¬ Tier.Pinned Y (clan x.m i) (x.m i) := by
  have p : D.mode i = .pin := by
    cases e : D.mode i with
    | off => rw [closed_off z₀ e] at a; contradiction
    | pin => rfl
    | full => rw [closed_full z₀ e] at a; contradiction
  have m := z₀.old.fixed i trivial
  have s := expired a
  have k := (ends z₀ i).trans p
  have e : rename x D i = x.m i := if_neg (by rw [p];decide)
  change node P.mate x D u (rename x D i) = _ at s
  simp only [node,k] at s
  rw [e] at s
  have t : x.nodes (x.m i) = .fork u f y.toBed y.nodes := by
    cases a₀ : x.nodes (x.m i) <;> rw [a₀] at s
    · contradiction
    · contradiction
    simp only [shorter,Twig.fork.injEq] at s
    exact Twig.fork.injEq .. |>.mpr ⟨by omega,s.2⟩
  refine ⟨p,t,?_⟩
  intro v
  have g := z₀.clear i trivial
  rw [closed_clan (closed_all x.m) (show All i from trivial),t] at g
  exact (g.pinned v).not_ge z₀.step

end Patch

end
end FastLDMI.Gliding
