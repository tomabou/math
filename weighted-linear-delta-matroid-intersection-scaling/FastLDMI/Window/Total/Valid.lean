import FastLDMI.Window.Total.Blank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}
variable [DecidableEq K] {W W₁ : H V → Record (H V)} {X : Sheet (H V) K}
  {C : Clerk (H V) K} {κ : ℕ}

structure Setup (P : Tier.Book V K) (Y : Tier.Bin V K) (x : Store V K)
    (L : Polar.Change V K) (t : Finset V) (c θ : ℤ) : Prop where
  cache : Tier.Cache P Y All x L
  clear : Tier.Clear Y All x θ
  active : Active P.toInput x t c
  stopped : Stopped x.m (tight x.q x.B) t

namespace Setup
variable (o : Setup P Y x L t c θ)
include o

theorem input : Current x.m x.B t x.q c := by
  have h := o.cache.toSheet
  have f (i) (v : i ∈ t) := h.single (i := i) trivial (o.active.single i v)
  refine ⟨⟨fun i => h.fixed i trivial,h.alt (Span.all V),fun _ _ _ _ e => e,
    f,?_⟩,fun _ => h.parity trivial,o.active.parity⟩
  exact fun i v j e => h.isolated trivial (o.active.single i v) trivial (e.trans (f _ v).symm)

abbrev model := o.input.base.proper.model

theorem unit_stride (v : Plan x.m x.B t x.q c d) :
    Stride x d 1 :=
  ⟨by decide,v.feasible,fun i _ _ _ _ h _ => (o.cache.stored _ trivial).positive h⟩

theorem chosen {p : Keys (H V)} (a : Context o.model (augmented x.q c) c p s)
    (b : s.Closed o.model) :
    Plan x.m x.B t x.q c (plan x.m (tight x.q x.B) t s) := by
  have y := o.input
  exact ⟨y,o.cache.toSheet.allowed (Span.all V),y.base.shape o.stopped b,
    y.base.fixed o.stopped b a.stable,y.base.grading o.stopped b y.priced a.graded,
    y.base.clear o.stopped b,y.base.power o.stopped b⟩

structure Selected (d : Decision V K) (s : State (H V) K) : Prop where
  plan : Plan x.m x.B t x.q c d
  closed : s.Closed o.model
  internal : d = Motion.plan x.m (tight x.q x.B) t s

theorem departure (y : o.Selected d s) (a : Stride x d u) (b : u ≤ θ) :
    Departure x t s P Y L d u c θ := by
  have p : Tier.Move P Y x L d u θ := by
    refine ⟨o.cache,o.clear,b,a,⟨_,_,y.plan⟩,?_⟩
    intro i h j k
    rw [y.internal] at k
    exact o.input.base.point o.stopped y.closed h k
  exact ⟨p,y.plan,o.stopped,y.closed,y.internal⟩

end Setup

end Total

end
end FastLDMI.Gliding
