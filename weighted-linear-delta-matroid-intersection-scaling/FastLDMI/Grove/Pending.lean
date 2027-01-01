import FastLDMI.Grove.Stage

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove
open Arbor Polar Motion Isle
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

theorem pending (z : Arbor.Change (subproblem C P) x L d u)
    (r : ∀ i, d.mode i = .full → i ∈ C) :
    Pending (subproblem C P) (layer C P.mate x d u) (d.forward*L) := by
  classical
  refine ⟨z.fixed,?_,z.local_new,z.unit,z.contact,z.time.price⟩
  intro h k
  change rename x d h = h at k
  change Tip _ (fun i => rename x d i = h) h _ _ (node C P.mate x d u h)
  cases s : d.mode h with
  | off =>
    obtain ⟨w,t⟩ := z.old_region k (.inr (by rw [s]; decide))
    rw [← t,node,s]; exact .closed (z.still w s)
  | pin =>
    obtain ⟨w,t⟩ := z.old_region k (.inr (by rw [s]; decide))
    rw [← t,node,s]; exact z.shorten w s
  | full =>
    obtain ⟨w,t⟩ := z.root_region k s
    rw [t,node,s]
    apply Tip.closed
    by_cases m : Many x d h
    · simpa only [if_pos m] using z.grow s w m
    obtain ⟨f,b⟩ := z.old_region k (.inl m)
    have y := b.trans t
    simp only [if_neg m]
    apply patch (z.lengthen s w f y) rfl
    · intro i a; change (fun i => x.m i = h) i
      rw [y]; exact a
    · intro i a; exact r i ((z.same ((show d.group i = h from a).trans w.symm)).trans s)

def post (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ)
    (L : Matrix V V K) := (undo (layer C m x d u)).forward * (d.forward * L)

def basis (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ)
    (L : Matrix V V K) := (Prune.shear univ (next C m x d u)).forward * post C m x d u L

def source (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ)
    (f : V → K) := (f ᵥ* d.back) ᵥ* (undo (layer C m x d u)).back

def testRow (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ)
    (f : V → K) := source C m x d u f ᵥ* (Prune.shear univ (next C m x d u)).back

namespace Unit
variable (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q p f C d)
include z w

theorem interim : Pending (subproblem C P) (layer C P.mate x d 1) (d.forward*L) := by
  apply pending (z.change w)
  intro i e
  by_contra t
  rw [w.off _ t] at e; contradiction

theorem after : Scene P C (next C P.mate x d 1) (post C P.mate x d 1 L) :=
  ⟨(interim z w).finish (alt z.skew C),z.ordinary,z.skew⟩

theorem pass (b : Beam C x.q p f) : Pass P C x L p f 1
    (next C P.mate x d 1) (post C P.mate x d 1 L) (source C P.mate x d 1 f) := by
  have k := interim z w
  let a := undo (layer C P.mate x d 1)
  have e : a.Coherent := k.undo_ok
  have m : Respects (d.next x.m x.q 1) (d.next x.m x.q 1) a.back := k.allowed
  have j : Borderless (inside C) a.back :=
    fun _ _ n => Stage.group z w _ _ (e.localBack n)
  have t := stationary e m (Stage.group z w) (Stage.local_stage z w) (Stage.basis z w)
    (f ᵥ* d.back)
  have r := (Stage.travel z w).compose t (Stage.local_stage z w) (Stage.basis z w)
  rw [add_zero] at r
  exact ⟨after z w,(Stage.move z w b).move j m,r⟩

theorem done (b : Beam C x.q p f) : Pass P C x L p f 1
    (clean C P.mate x d 1) (basis C P.mate x d 1 L) (testRow C P.mate x d 1 f) := by
  have k := pass z w b
  have j := k.compose (clipped k.scene k.beam univ)
  rw [add_zero] at j; exact j
end Unit


end
end FastLDMI.Grove
