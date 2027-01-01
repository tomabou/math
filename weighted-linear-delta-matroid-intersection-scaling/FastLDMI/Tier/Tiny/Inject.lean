import FastLDMI.Tier.Tiny.Given

/-! # Embedding the repaired ordinary forest in the active directory -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


structure Space (P : Book V K) (Y : Bin V K) (c : V → Prop)
    (X : Matrix V V K) : Prop where
  empty : EmptyOn Y c
  spare : ∀ i, c i → P.offset i = 0
  alt : Alt X

namespace Space

variable (g : Space P Y c X)
include g

theorem sub (s : ∀ i, d i → c i) : Space P Y d X :=
  ⟨fun i p => g.empty _ (s i p),fun i p => g.spare _ (s i p),g.alt⟩

theorem atom (o : OnPart (P.plain X) c A M) : Atom P Y c M X A :=
  ⟨g.empty,g.spare,g.alt,o⟩

theorem sheet {x : Bed V K} (f : Surface (P.plain X) c x A)
    (z : Glued (P.plain X) c x A M) : Sheet P c x M := by
  have t := z.sheet f g.alt
  refine ⟨f.fixed,?_,t.block,t.price,t.skew,t.diag,t.border⟩
  intro i p
  have a := f.faces i p
  apply ((g.sub fun _ j => j.1).atom (z.2 (x.m i))).face a
  intro w
  exact ⟨fun j => ⟨fun d => (a.isolated _ a.center w _ d).symm,
    fun v => v.symm ▸ a.center⟩,w,a.point w⟩

theorem stored (f : Arbor.Real (P.plain X) c h q A v)
    (o : OnPart (P.plain X) c A M) : Stored P Y c h q M v := by
  induction f generalizing M with
  | point t => exact .point (g.atom o) t
  | pair t => exact .pair (g.atom o) t
  | @fork c h q L l f x N b r k ih =>
    obtain ⟨A,u⟩ := glue (P.plain X) c x N
    have s := g.atom o
    have m := plain_branch r g.alt u o
    refine .fork ⟨⟨r.positive,r.center,r.ordinary,r.parity,r.ready,r.prices,?_,?_⟩,
      g.sheet r.low u,r.split,m.map⟩ ?_
    · intro U _ _ e a
      rw [s.tile a]
      exact r.base a
    · intro U _ _ e a i d
      rw [s.tile a]
      exact r.top a i d
    exact fun i p => ih i p (g.sub (fun _ t => t.1)) (u.2 _)

theorem enter (f : Forest (P.plain X) c x A) :
    ∃ M, Cache P Y c x M ∧ Glued (P.plain X) c x.toBed A M := by
  obtain ⟨M,z⟩ := glue (P.plain X) c x.toBed A
  exact ⟨M,⟨g.sheet f.toSurface z,fun i p =>
    (g.sub (fun _ t => t.1)).stored (f.stored i p) (z.2 _)⟩,z⟩

end Space

end
end FastLDMI.Tier.Tiny
