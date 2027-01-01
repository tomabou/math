import FastLDMI.Isle.Expand
import FastLDMI.Hunt.Paid

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

structure Scene (P : Input V K) (C : Finset V) (x : Store V K) (L : Matrix V V K) : Prop where
  forest : Forest (subproblem C P) All x L
  ordinary : ∀ i ∈ C, P.mate i ≠ i
  skew : Alt P.mat

structure Beam (C : Finset V) (q : V → ℤ) (p : ℤ) (f : V → K) : Prop where
  localize : ∀ i ∉ C, f i = 0
  source : ∀ i, f i ≠ 0 → p ≤ q i

namespace Scene
variable (z : Scene P C x L)
include z

theorem out (m : i ∉ C) : x.m i = i :=
  z.forest.single trivial (if_neg m)

theorem singleton (m : i ∉ C) (n : x.m j = x.m i) : j = i :=
  z.forest.isolated trivial (if_neg m) trivial n

theorem internal (m : i ∈ C) : x.m i ∈ C := by
  by_contra p
  have a := z.singleton p (j:=i) (z.forest.fixed i trivial).symm
  exact p (a ▸ m)

theorem keep (i : V) : x.m i ∈ C ↔ i ∈ C :=
  ⟨fun a => by by_contra n; exact n ((z.out n) ▸ a),z.internal⟩

theorem link (n : x.m i = x.m j) : i ∈ C ↔ j ∈ C := by
  rw [← z.keep i,n,z.keep]

theorem border : Borderless (inside C) L := fun _ _ m => z.link (z.forest.whole.1 m)

theorem masked (o : i ∉ C ∨ j ∉ C) : x.B i j = 0 := by
  rw [z.forest.whole.2.2]
  exact no_contact z.border o

theorem trim : Forest P (inside C) x L :=
  (agreement C P).reverse.forest (z.forest.trim
    ⟨fun _ _ => trivial,fun _ _ _ _ a => (z.link a).mp⟩)

theorem multiple (v : i ∈ C) : x.m (P.mate i) = x.m i :=
  z.trim.same v

theorem ready (u : Beam C x.q p f) : Hunt.Ready x.m x.B x.q p f C := by
  refine ⟨z.forest.active (alt z.skew C)
    ⟨fun _ v => (notMem_empty _ v).elim,fun _ v => (notMem_empty _ v).elim⟩,
    z.forest.allowed (Span.all V),u.source,fun _ => z.internal,fun _ => z.out,?_,?_⟩
  · intro i m; simp [Hunt.contacts,u.localize i m]
  · intro i m j; simp [Hunt.contacts,tight_apply,z.masked (i:=i) (j:=j) (.inl m)]

theorem change (a : Hunt.Action x.m x.B x.q p f C d) :
    Arbor.Change (subproblem C P) x L d 1 := by
  refine ⟨z.forest,alt z.skew C,z.forest.unit_stride a.plan,⟨∅,-p,a.plan⟩,?_⟩
  intro i s j hg
  have e : i ∉ C := fun m => z.ordinary i m (s _ (z.multiple m))
  have n : d.mode i ≠ .full := by rw [a.off i e]; decide
  exact s j (a.plan.shape.single hg n).symm

theorem advance (a : Hunt.Action x.m x.B x.q p f C d) :
    Scene P C (Arbor.advance (pad C P.mate) x d 1) (basisAfter (pad C P.mate) x d 1 L) :=
  ⟨(z.change a).advance,z.ordinary,z.skew⟩
end Scene


end
end FastLDMI.Isle
