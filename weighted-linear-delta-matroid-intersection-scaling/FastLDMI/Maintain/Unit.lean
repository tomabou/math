import FastLDMI.Maintain.Code.Apply

/-! # Executed unit move on an arbitrary realized price forest -/

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Arbor
open Polar Motion
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {x : Store V K} {L : Matrix V V K}
  {t : Finset V} {c : ℤ} {u : ℤ} {p : Decision V K}

structure Active (P : Input V K) (x : Store V K)
    (t : Finset V) (c : ℤ) : Prop where
  single : ∀ i ∈ t, P.mate i = i
  parity : ∀ i ∈ t, x.q i % 2 = c % 2

namespace Forest
variable (w : Forest P All x L)
include w

theorem active (a : Alt P.mat) (z : Active P x t c) : Current x.m x.B t x.q c := by
  have f := fun i h => w.single (i := i) trivial (z.single i h)
  refine ⟨⟨fun i => w.fixed i trivial,w.toSurface.skew (Span.all V) a,
    fun _ _ _ _ h => h,f,?_⟩,fun i => w.parity trivial,z.parity⟩
  exact fun i h j e => w.isolated trivial (z.single i h) trivial (e.trans (f i h).symm)

omit [Fintype V] in
theorem positive (i : V) {l : ℤ} {g : V → K} {y : Bed V K} {a : V → Twig V K}
    (n : x.nodes (x.m i) = .fork l g y a) : 1 ≤ l := by
  have v := w.stored i trivial
  rw [n] at v
  cases v with
  | fork h _ => have := h.positive; omega

theorem unit_stride (p0 : Plan x.m x.B t x.q c p) : Stride x p 1 :=
  ⟨by decide,p0.feasible,fun i _ _ _ _ h _ => w.positive i h⟩

end Forest

theorem moving_price (r : Plan x.m x.B t x.q c p)
    (i : V) (a : i ∈ t) : (advance P.mate x p u).q i = x.q i - u := by
  have v := (p.step_neg x.m i).mpr (.inl ⟨(r.shape.special a).1,r.input.alone.fix _ a⟩)
  change x.q i + u * p.step x.m i = _
  rw [v,mul_neg_one,sub_eq_add_neg]

variable [DecidableEq K]

namespace Code

def chosen (d : Axis V) (x : Store V K) (t : Finset V) :=
  Motion.Code.decision d (snapshot x t)

theorem plan (d : Axis V) (w : Forest P All x L) (a : Alt P.mat)
    (z : Active P x t c) (v : Stopped x.m (tight x.q x.B) t) :
    Plan x.m x.B t x.q c (chosen d x t) :=
  (w.active a z).run (w.toSurface.allowed (Span.all V)) v (d.sum d)

theorem scope {R : Type} (d : Axis V) (b : Base x.m (tight x.q x.B) t)
    (v : Stopped x.m (tight x.q x.B) t) {g : V → R}
    (loc : LocalTo g (tight x.q x.B)) (fixed : ∀ i, g (x.m i) = g i) :
    Scope x.m g t (chosen d x t) :=
  b.scope v (Scan.complete b.proper.facts (d.sum d)) loc fixed

theorem change (d : Axis V) (w : Forest P All x L) (a : Alt P.mat)
    (z : Active P x t c) (v : Stopped x.m (tight x.q x.B) t)
    (s : Stride x (chosen d x t) u) : Change P x L (chosen d x t) u :=
  ⟨w,a,s,⟨t,c,plan d w a z v⟩,(scope (g := fun _ => ()) d (w.active a z).base v
    (fun _ _ _ => rfl) (fun _ => rfl)).point⟩

structure Correct (P : Input V K) (x : Store V K) (L : Matrix V V K)
    (t : Finset V) (d : Axis V) (y : Finset V × Store V K) : Prop where
  choices : ∀ i, i ∈ y.1 ↔ Pivotable x.m (tight x.q x.B) t i
  next : y.1 = ∅ → Forest P All y.2 (basisAfter P.mate x (chosen d x t) 1 L)
  prices : y.1 = ∅ → ∀ i ∈ t, y.2.q i = x.q i - 1

theorem stops (d : Axis V) (b : Base x.m (tight x.q x.B) t)
    (h : Motion.Code.choices d (snapshot x t) = ∅) : Stopped x.m (tight x.q x.B) t := by
  intro i r
  have e := (Motion.Code.mem_choices d (x := snapshot x t) b i).mpr r
  rw [h] at e
  exact notMem_empty _ e

theorem correct (d : Axis V) (w : Forest P All x L) (a : Alt P.mat)
    (z : Active P x t c) : Correct P x L t d (step d (P.mate,x,t)) := by
  have b := (w.active a z).base
  refine ⟨Motion.Code.mem_choices d (x := snapshot x t) b,?_,?_⟩
  · intro h
    have v := stops d b h
    exact (change d w a z v (w.unit_stride (plan d w a z v))).advance
  exact fun h i hi => moving_price (P := P) (plan d w a z (stops d b h)) i hi

theorem unit (d : Axis V) (w : Forest P All x L) (a : Alt P.mat)
    (z : Active P x t c) :
    ∃! r : (Finset V × Store V K) × ℕ,
      (execute d K).run (P.mate,x,t) r.1 r.2 ∧
      r.2 ≤ 192000*(Fintype.card V+1)^2 ∧ Correct P x L t d r.1 := by
  refine ⟨(step d (P.mate,x,t),(execute d K).time (P.mate,x,t)),
    ⟨⟨rfl,rfl⟩,?_,correct d w a z⟩,fun _ h => Prod.ext h.1.1 h.1.2⟩
  rw [← d.length_eq]
  exact (execute d K).bounded _

end Code
end
end FastLDMI.Arbor
