import FastLDMI.Tier.Route.Chain
import FastLDMI.Tier.Sectional.Gain

/-! # Recovering the two endpoint prices of each old event -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}


def lower (e : V ≃ Fin m) (s : Traverse.Entry V K) : Fin m → ℤ :=
  raised (Trial.region e s) (e s.item.hub) (-s.item.len) (s.deck.q ∘ e.symm)

theorem upper (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    raised (Trial.region e s) (e s.item.hub) s.item.len (lower e s) =
      s.deck.q ∘ e.symm := by
  ext i
  classical
  simp only [raised,lower,Sectional.extend,grow]
  split_ifs <;> omega

namespace Step
variable (z : Step policy x s y)
include z

theorem upper_eq (e : V ≃ Fin m) :
    y.q ∘ e.symm = raised (Trial.region e s) (e s.item.hub) s.item.len (lower e s) := by
  rw [upper,z.deck.1]

theorem away (e : V ≃ Fin m) (u : ¬Trial.region e s f) :
    lower e s f = (x.q ∘ e.symm) f := by
  rw [lower,raised,extend_ne u,z.deck.1,Function.comp_apply,Function.comp_apply,
    (z.outside u).2.1]

theorem unchanged (e : V ≃ Fin m) (u : s.frame = none) :
    lower e s = x.q ∘ e.symm := by
  ext f
  by_cases t : Trial.region e s f
  · rw [lower,raised,extend_eq t,grow,Function.comp_apply,Function.comp_apply,(z.inside t).2]
    have p := (z.scope _).mp t
    cases z with
    | @openAt y h a b d w v =>
      obtain ⟨_,_,g⟩ := v.valid.stored v.fixed
      cases v.disk.link g with
      | packet => contradiction
      | @ordinary row B c N branch =>
        change (if f = e h then y.q (e.symm f) + -d else y.q (e.symm f) - -d) = B.q (e.symm f)
        rw [branch.prices _ p]
        simp only [Equiv.symm_apply_eq]
        split_ifs <;> omega
  exact z.away e t

theorem frame {v : Batch.Frame V K} (u : s.frame = some v) :
    (v.collect s.item.hub).low.toBed = s.item.low ∧
    (v.collect s.item.hub).initial = s.origin := by
  cases z with
  | openAt w =>
    obtain ⟨_,_,g⟩ := w.valid.stored w.fixed
    cases w.disk.link g with
    | ordinary => contradiction
    | packet =>
      cases Option.some.inj u
      exact ⟨rfl,rfl⟩

theorem source (e : V ≃ Fin m) {v : Batch.Frame V K} (u : s.frame = some v)
    (t : Trial.region e s f) :
    (x.q ∘ e.symm) f = ((v.collect s.item.hub).low.q ∘ e.symm) f := by
  rw [Function.comp_apply,(z.inside t).2,← (z.frame u).1]
  rfl

theorem target (e : V ≃ Fin m) {v : Batch.Frame V K} (u : s.frame = some v)
    (t : Trial.region e s f) :
    lower e s f = (Trial.packet e s v).target ((v.collect s.item.hub).low.q ∘ e.symm) f := by
  obtain ⟨_,_,_,_,_,g⟩ := z.good.receipt v u
  have c := Tier.Emit.local_span s.deck e s.item.hub
  obtain ⟨a,m⟩ := c.fill _ g.linked.start
  obtain ⟨b,n⟩ := c.fill _ g.center
  have p := (z.good.group _).mpr t
  obtain ⟨i,l⟩ := c.fill _ p
  have y := congrFun (g.linked.flip c m n) i
  have ma : i = a ↔ f = e (v.collect s.item.hub).initial := by
    rw [← c.inj.eq_iff,m,l,Equiv.symm_apply_eq]
  have mb : i = b ↔ f = e s.item.hub := by
    rw [← c.inj.eq_iff,n,l,Equiv.symm_apply_eq]
  simp only [flipPrice,mem_singleton,ma,mb] at y
  change (v.collect s.item.hub).base _ = _ at y
  rw [Function.comp_apply,l] at y
  rw [lower,raised,extend_eq t,grow,Function.comp_apply,g.price _ p]
  simp only [Equiv.symm_apply_eq]
  change _ = flipPrice (flipPrice _ {e (v.collect s.item.hub).initial}) {e s.item.hub} f
  simp only [flipPrice,mem_singleton,Function.comp_apply]
  rw [← y]
  split_ifs <;> omega

end Step


end
end FastLDMI.Tier.Route
