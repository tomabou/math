import Rank2.OnlineFrame.Prepare
import Rank2.OnlineFrame.Absent
import Rank2.OnlineStrips.Donor

/-! Dynamic headers for supplementary panels. Each header contains
a direct label map and evaluators for the two stored matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

open Frame
variable {D : Support m} {s : Stand A D e} {l : Stands A Y e}

structure Header (s : Stand A D e) (c b : ℕ) where
  value : Labels (Space.Slots D e) (Line m)
  correct : value = s.labels
  input : Inputs s.view c b

abbrev Headers (l : Stands A Y e) (c b : ℕ) :=
  ∀ i : Ref Y, Header (l i.idx) c b

namespace Header

@[macro_inline] def pull (x : Header s c b) {p : Code B A} (u : EC p c a) :
    Header (s.pull p) c (a+b+1) :=
  ⟨x.value,x.correct,x.input.pull u⟩

@[macro_inline] def mono (x : Header s c b) (hc : c ≤ d) (hb : b ≤ a) :
    Header s d a :=
  ⟨x.value,x.correct,fun i j => (x.input.left i j).mono hc hb,
    fun i j => (x.input.rows i j).mono hc hb⟩

@[macro_inline] def blank (h : 0 < c) :
    Header (Stand.empty A D e) c b :=
  ⟨Sum.inr,rfl,
    fun _ _ => (EC.lit false h).mono le_rfl (by omega),
    fun _ _ => (EC.lit false h).mono le_rfl (by omega)⟩

@[macro_inline] def choose (x : Headers l c b) (h : 0 < c)
    {i : Option Y.nodes} (u : Option (Ref Y)) (hu : u.map Ref.idx = i) :
    Header (Stands.readAt l i) c b := by
  subst i
  cases u with
  | none => exact blank h
  | some v => exact x v
end Header

/-- Store one label map per group in the balanced frame bundle. -/
abbrev Group (Z : Memory m p) (e : I → Line m) :=
  Balanced.Box Ref.idx (fun i => id (α:=Renovate.Names Z e i)) (Renovate.order Z)

namespace Group

variable [Fintype I]

noncomputable def value (A : Wire) (t : Group Z e) : Renovate.Storage Z e :=
  Balanced.Box.value A (Renovate.Bundle Z e) t

@[macro_inline] def headers (d : Balanced.Layout Ref.idx (Renovate.order Z))
    (t : Group Z e) (hc : 2*levels m+16 ≤ c) :
    Headers (Renovate.load (value A t)) c 0 := by
  intro i
  let f := Balanced.read (A:=A) (V:=Renovate.Bundle Z e) (c:=c)
    d t i (by simp) (Roots.length_le Z)
  exact ⟨t.get i (by simp),t.correct A (Renovate.Bundle Z e) i (by simp),Inputs.read (f.seq EC.snd) (by omega)⟩
end Group
end Rank2.OnlineStrips
