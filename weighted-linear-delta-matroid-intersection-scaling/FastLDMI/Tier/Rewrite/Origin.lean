import FastLDMI.Tier.Rewrite.Slice

/-! # The local state beneath an old positive branch -/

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

open Traverse Polar.Frontier
variable {m : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {v : Batch.Frame V K} {d : Disk V K} {p' q' : V → ℤ}
  {policy : Policy} {z z' : Traverse.State V K} {view : Traverse.View V K}
  {n₀ n₁ : ℕ}


structure Origin (e : V ≃ Fin m) (z z' : Traverse.State V K) (s : Traverse.Entry V K)
    (P : Book V K) (M : Polar.Change V K)
    (Q : Book V K) (A : Polar.Change V K) (f : V → K) (p : V → ℤ) : Prop
    extends Base P Q (z'.part s.item.hub) s.item.hub z'.q M s.item.len f p s.item.low A where
  children : ∀ i, z'.m i = s.item.hub →
    Stored Q z.bank (z.part (z.m i)) (z.m i) z.q A (z.nodes (z.m i))
  coord : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V},
    Span (z'.part s.item.hub) a →
    block a M = block (e ∘ a) (Stream.motion e s) * block a A

omit [Fintype V] [DecidableEq V] [Field K] in
theorem move_split (g : C h) (d : ∃ i, C i ∧ x.m i ≠ x.m h) (b : V) :
    ∃ i, C i ∧ x.m i ≠ x.m b := by
  by_cases u : x.m h = x.m b
  · obtain ⟨i,c,n⟩ := d
    exact ⟨i,c,fun t => n (t.trans u.symm)⟩
  exact ⟨h,g,u⟩

namespace Origin

theorem load (e : V ≃ Fin m) (g : Route.Step policy z s z')
    (u : Stored P z'.bank (z'.part s.item.hub) s.item.hub z'.q M (z'.nodes s.item.hub)) :
    ∃ Q A f p, Origin e z z' s P M Q A f p := by
  cases g with
  | @openAt x h i j l w t =>
    have y : Scope (write z' h l w) (z'.part h) := fun _ =>
      (Unroll.mem_covers z'.toStripe h _).symm
    have r : ∀ i, z'.part h i → (write z' h l w).item.row i = w.row i :=
      fun _ b => if_pos b
    have a := Stream.good t
    cases t.disk.link u with
    | @ordinary f B c N b k =>
      refine ⟨P,N,f,B.q,⟨⟨b.toStem,b.low,b.split,fun _ _ => rfl,fun _ _ => rfl,
        fun _ => rfl⟩,fun _ h => t.recover_low k h,?_⟩⟩
      intro U _ _ e₀ d
      obtain ⟨j,p⟩ := d.fill _ b.center
      rw [y.motion d e a p r]
      have v : block (e ∘ e₀) (Stream.primary e (write z' h l (direct z'.bank h f B c))) =
          (1 : Polar.Change U K) := restrict_one (span_lift (y.index d e))
      rw [v,Matrix.one_mul]
      exact b.map d j p
    | @packet P₀ A N D f t₀ =>
      refine ⟨P₀,N,Star.unitVec K h,D.base,
        ⟨⟨t₀.stem,t₀.children.toSheet,move_split t₀.old.center t₀.old.split h,
          t₀.linked.mate,t₀.linked.payment,fair_file t₀⟩,
          fun _ h => t.recover_low t₀.children h,?_⟩⟩
      intro U _ _ e₀ d
      obtain ⟨j,p⟩ := d.fill _ t₀.old.center
      obtain ⟨k,n⟩ := d.fill _ t₀.center
      let v : Batch.Frame V K := ⟨D,some f,z'.bank.under h,l⟩
      rw [y.motion d e a p r,y.packet d e a (v:=v) rfl p n,Matrix.mul_assoc,
        Installed.effect t₀.linked d p n,t₀.old.map d j p]
      rfl

variable (g : Origin e z z' s P M Q A f p)
include g

theorem lower (t : Route.Step policy z s z') (w : z'.m i = s.item.hub) :
    Route.lower e s (e i) = p i := by
  have u : Trial.region e s (e i) := by simpa [Trial.region,t.scope] using w
  rw [Route.lower,raised,extend_eq u,grow]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,e.injective.eq_iff,t.deck.1,g.prices _ w]
  split_ifs <;> omega

end Origin

end
end FastLDMI.Tier.Rewrite
