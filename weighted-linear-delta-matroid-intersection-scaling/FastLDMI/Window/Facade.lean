import FastLDMI.Window.Dormant

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}

/-!
# Two presentations of one endpoint

An `Arrival` allows trial searches to use the old stack tops until
the next interval actually starts. The low forest of every released
component is justified by the positive branch from the preceding
interval.
-/

abbrev display (x : Store V K) (t : Finset V) := problem x.m (tight x.q x.B) t

def shear (x : Store V K) (i : V) :=
  if x.q (x.m i) = x.q i then -(undo x).rate i else 0

def drift (x : Store V K) : H V → K := Sum.elim (shear x) 0

structure Arrival (x : Store V K) (t : Finset V) : Prop where
  pending : ∃ P Y L θ, Tier.Pending P Y x L θ
  base : Base x.m x.B t
  expires : ∀ h y f, x.m h = h → below x h = some (y,f) →
    ∃ (P : Tier.Book V K), ∃ q L u M,
      Tier.Branch P (fun i => x.m i = h) h q L u f y.toBed M

theorem arrival {c : ℤ} (w : Tier.Move P Y x L d u θ)
    (p : Plan x.m x.B t x.q c d) : Arrival (stage P.mate x d u) t := by
  refine ⟨⟨_,_,_,_,w.pending⟩,⟨w.fixed,p.alt,p.input.alone.inj,?_,?_⟩,?_⟩
  · intro i a
    change rename x d i = i
    simp only [rename,(p.shape.special a).1,reduceCtorEq,if_false]
    exact p.input.alone.fix _ a
  · intro i a j n
    have v : rename x d i = i := by
      simp only [rename,(p.shape.special a).1,reduceCtorEq,if_false]
      exact p.input.alone.fix _ a
    have b : d.group i = d.group j := w.rename_iff.mp (v.trans n.symm)
    exact p.input.alone.only _ a j
      ((w.single (by rw [(p.shape.special a).1]; decide) b).symm.trans (p.input.alone.fix _ a))
  intro h y f q a
  obtain ⟨_,_,M,b⟩ := expires w q a
  exact ⟨P,x.q,L,u,M,b⟩

end
end FastLDMI.Gliding
