import FastLDMI.Tier.Route.Price

/-! # All old-step factors respect the recovered endpoint prices -/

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

namespace Step
variable (z : Step policy x s y)
include z


theorem ready (e : V ≃ Fin m) :
    Polar.Ready (x.q ∘ e.symm) (e s.origin) (base e s) := by
  have a := z.good
  refine ⟨by simp [base,a.row],?_⟩
  intro i t
  have p : e.symm i ∈ s.item.scope := by
    by_contra u
    exact t (a.localRow _ u)
  have m := (z.scope _).mp p
  simp only [Function.comp_apply,Equiv.symm_apply_apply,
    (z.inside p).2,(z.inside a.origin).2]
  cases z with
  | @openAt y h a b d w v =>
    obtain ⟨_,_,_,_,_,b,_⟩ := v.old
    apply b.ready.2 _ m
    exact (if_pos m : (if y.m (e.symm i) = h then w.row (e.symm i) else 0) = _)
      ▸ (show (if y.m (e.symm i) = h then w.row (e.symm i) else 0) ≠ 0 from t)

theorem contact_filter (e : V ≃ Fin m) :
    Respects (-(x.q ∘ e.symm)) (x.q ∘ e.symm) (contact e s) := by
  intro i j h
  obtain ⟨u,v⟩ := (Trial.localize e z.good).skew i j h
  have m := (z.scope _).mp u
  have n := (z.scope _).mp v
  rw [Pi.neg_apply,Function.comp_apply,Function.comp_apply,(z.inside u).2,(z.inside v).2]
  have t : s.item.low.B (e.symm i) (e.symm j) ≠ 0 := by
    unfold Trial.region at u v
    unfold contact at h
    rw [of_apply,if_pos (And.intro u v)] at h
    exact h
  cases z with
  | openAt w =>
    obtain ⟨_,_,_,_,_,b,_⟩ := w.old
    exact b.low.price _ _ m n t

theorem primary_filter (e : V ≃ Fin m) :
    Preserves (lower e s) (x.q ∘ e.symm) (primary e s) := by
  have h := confined_primary z.good (Trial.localize e z.good)
  have w := confined_split h
  rw [← confined_eq.mp h]
  cases t : s.frame with
  | none =>
    rw [Stream.primary,t,z.unchanged e t]
    simpa using Preserves.one (K:=K) (x.q ∘ e.symm)
  | some v =>
    have p : Preserves ((Trial.packet e s v).target ((v.collect s.item.hub).low.q ∘ e.symm))
        ((v.collect s.item.hub).low.q ∘ e.symm) (primary e s) := by
      rw [Stream.primary,t]
      exact (packet_valid e z.good _ t).preserves
    exact ⟨w.iso p.toIso,w.respects p.filtered (fun _ => z.target e t)
      (fun _ => z.source e t) (fun _ => z.away e)⟩

theorem filter (e : V ≃ Fin m) :
    Preserves (lower e s) (x.q ∘ e.symm) (motion e s) :=
  (z.primary_filter e).mul (fuse_price (z.ready e) (contact_alt z.good e) (z.contact_filter e))

end Step


end
end FastLDMI.Tier.Route
