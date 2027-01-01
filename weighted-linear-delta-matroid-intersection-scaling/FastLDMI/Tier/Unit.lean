import FastLDMI.Tier.Layer
import FastLDMI.Maintain.Unit

/-! # Executing the charged scan above a sealed frontier -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}


variable {t : Finset V} {c : ℤ} {p : Decision V K} {B : Matrix V V K} {J : Finset V}

namespace Cache
variable (w : Cache P Y All x M)
include w

omit [Fintype V] in
theorem active (z : Active P.toInput x t c) : Current x.m x.B t x.q c := by
  have f := fun i h => w.single (i := i) trivial (z.single i h)
  refine ⟨⟨fun i => w.fixed i trivial,w.toSheet.alt (Span.all V),
    fun _ _ _ _ h => h,f,?_⟩,fun i => w.parity trivial,z.parity⟩
  exact fun i h j e => w.isolated trivial (z.single i h) trivial (e.trans (f i h).symm)

omit [Fintype V] in
theorem positive (i : V) {l : ℤ} {g : V → K} {y : Bed V K} {a : V → Twig V K}
    (n : x.nodes (x.m i) = .fork l g y a) : 1 ≤ l := by
  have v := w.stored i trivial
  have := v.positive n; omega

theorem unit_stride (p0 : Plan x.m x.B t x.q c p) : Stride x p 1 :=
  ⟨by decide,p0.feasible,fun i _ _ _ _ h _ => w.positive i h⟩


end Cache

variable [DecidableEq K]
open Arbor.Code
namespace Cache
variable (w : Cache P Y All x M) (z : Active P.toInput x t c)
include w z

theorem plan (d : Axis V) (v : Stopped x.m (tight x.q x.B) t) :
    Plan x.m x.B t x.q c (chosen d x t) :=
  (w.active z).run (w.allowed (Span.all V)) v (d.sum d)

theorem motion (d : Axis V) (v : Stopped x.m (tight x.q x.B) t)
    (g : Clear Y All x θ) (b : u ≤ θ) (s : Stride x (chosen d x t) u) :
    Move P Y x M (chosen d x t) u θ :=
  ⟨w,g,b,s,⟨t,c,w.plan z d v⟩,(Arbor.Code.scope (g := fun _ => ()) d
    (w.active z).base v (fun _ _ _ => rfl) (fun _ => rfl)).point⟩

theorem select {R : Type} {f : V → R} {g : R → R → ℤ}
    (pos : ∀ i j, f i ≠ f j → 0 < g (f i) (f j))
    (j : Placed f g x.toBed)
    (v : Stopped x.m (tight x.q x.B) t)
    (d : Axis V) : Scope x.m f t (chosen d x t) :=
  Arbor.Code.scope d (w.active z).base v (j.price.localize pos) j.fixed

end Cache

structure UnitMove (P : Book V K) (Y : Bin V K) (x : Store V K) (M : Polar.Change V K)
    (θ : ℤ) (t : Finset V) (d : Axis V) (y : Finset V × Store V K) : Prop where
  choices : ∀ i, i ∈ y.1 ↔ Pivotable x.m (tight x.q x.B) t i
  empty : y.1 = ∅ → Stopped x.m (tight x.q x.B) t
  move : y.1 = ∅ → Move P Y x M (chosen d x t) 1 θ
  result : y.1 = ∅ → y.2 = advance P.mate x (chosen d x t) 1
  prices : y.1 = ∅ → ∀ i ∈ t, y.2.q i = x.q i - 1

theorem Cache.step (d : Axis V) (w : Cache P Y All x M) (z : Active P.toInput x t c)
    (g : Clear Y All x θ) (b : 1 ≤ θ) :
    UnitMove P Y x M θ t d (Arbor.Code.step d (P.mate,x,t)) := by
  have h := (w.active z).base
  refine ⟨Motion.Code.mem_choices d (x := snapshot x t) h,Arbor.Code.stops d h,?_,fun _ => rfl,?_⟩
  · intro e
    have v := Arbor.Code.stops d h e
    exact w.motion z d v g b (w.unit_stride (w.plan z d v))
  exact fun e i hi => moving_price (P := P.toInput) (w.plan z d (Arbor.Code.stops d h e)) i hi

theorem Cache.unit (d : Axis V) (w : Cache P Y All x M) (z : Active P.toInput x t c)
    (g : Clear Y All x θ) (b : 1 ≤ θ) :
    ∃! r : (Finset V × Store V K) × ℕ,
      (Arbor.Code.execute d K).run (P.mate,x,t) r.1 r.2 ∧
      r.2 ≤ 192000*(Fintype.card V+1)^2 ∧ UnitMove P Y x M θ t d r.1 := by
  refine ⟨(Arbor.Code.step d (P.mate,x,t),(Arbor.Code.execute d K).time (P.mate,x,t)),
    ⟨⟨rfl,rfl⟩,?_,w.step d z g b⟩,fun _ h => Prod.ext h.1.1 h.1.2⟩
  rw [← d.length_eq]
  exact (Arbor.Code.execute d K).bounded _

end
end FastLDMI.Tier
