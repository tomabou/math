import FastLDMI.Audit.FiniteCargo.Trials
import FastLDMI.Global.Concrete.Dispatch

/-! Preservation by the actual high rack. The fixed form is uniform over every sufficiently large column bound. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Dynamic
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {m n : ℕ}
  {r : Rig (Fin m) I K n} {c : Marked.Controller (Fin m) I K}
  {p : Finder.Plate.Process (Fin m) I K} {d : Data (Fin m) I}
  {x y : Packet (Fin m) I K} {a : I → ℤ} {q : Cap} {t : ℕ}

structure ValidRack (r : Rig (Fin m) I K n) (q : Rack (Fin m) I K) : Prop where
  boot : ∀ x y k, q.rebuild x y k → Bounded r y.2
  watch : ∀ a x y k, q.watch a x y k → Bounded r y.2.2
  refresh : ∀ l X G, Bounded r G → Bounded r (q.update l X G).val
  batch : ∀ a x y k, Bounded r x.2.2 → q.batch a x y k → Bounded r y.2.2

structure FixedRack (r : Rig (Fin m) I K n) (L : ℕ) (q : Rack (Fin m) I K) : Prop where
  boot : ∀ x y k, q.rebuild x y k → Fixed r L y.2
  watch : ∀ a x y k, q.watch a x y k → Fixed r L y.2.2
  refresh : ∀ l X G, Fixed r L G → Fixed r L (q.update l X G).val
  batch : ∀ a x y k, Fixed r L x.2.2 → q.batch a x y k → Fixed r L y.2.2

def Uniform (r : Rig (Fin m) I K n) (q : Rack (Fin m) I K) : Prop :=
  ∀ L, 2 < L → r.axes.len < L → FixedRack r L q

variable {f : Rack (Fin m) I K}

omit [Fintype I] in
theorem Uniform.limit (h : Uniform r f) :
    FixedRack r (max 2 r.axes.len+1) f :=
  h _ (by omega) (by omega)

omit [Fintype I] in
theorem Uniform.length (h : Uniform r f) (v : 2 ≤ r.axes.len) :
    FixedRack r (r.axes.len+1) f :=
  h _ (by omega) (by omega)

omit [Fintype I] in
theorem Uniform.bounded (h : Uniform r f) : ValidRack r f where
  boot := fun x y k e => (h.limit.boot x y k e).bounded
  watch := fun a x y k e => (h.limit.watch a x y k e).bounded
  refresh := by
    intro l X G b
    obtain ⟨L,u,w,s⟩ := b.enlarge
    exact ((h L u w).refresh l X G s).bounded
  batch := by
    intro a x y k b e
    obtain ⟨L,u,w,s⟩ := b.enlarge
    exact ((h L u w).batch a x y k s e).bounded

theorem high_uniform (h : CellAudit.Linked r p c) (d : Data (Fin m) I) :
    Uniform r (Marked.high c d) := by
  intro L u w
  constructor
  · rintro z _ _ ⟨rfl,_⟩
    exact Fixed.boot h u w z
  · rintro a x _ _ ⟨rfl,_⟩
    exact Fixed.watch h u w a x
  · exact fun l X G s => Fixed.refresh h u w s l X
  exact fun a x y k s v => Fixed.batch h u w (a:=a) (x:=x) (y:=y) (d:=d) (t:=k) s v

theorem high (h : CellAudit.Linked r p c) (d : Data (Fin m) I) :
    ValidRack r (Marked.high c d) :=
  (high_uniform h d).bounded

theorem rack_uniform (h : CellAudit.Linked r p c) (d : Data (Fin m) I) :
    Uniform r (Concrete.clear (Marked.high c d)) := by
  intro L u w
  have a := high_uniform h d L u w
  exact ⟨a.boot,a.watch,a.refresh,a.batch⟩

theorem rack (h : CellAudit.Linked r p c) (d : Data (Fin m) I) :
    ValidRack r (Concrete.clear (Marked.high c d)) :=
  (rack_uniform h d).bounded

omit [Fintype I] in
theorem ValidRack.prefix {U : Type} (z : Pulse U) (f : U → Rack (Fin m) I K)
    (h : ValidRack r (f z.val)) : ValidRack r (Spiral.staged z f) where
  boot := by
    rintro x y _ ⟨k,b,_⟩
    exact h.boot x y k b
  watch := by
    rintro a x y _ ⟨k,b,_⟩
    exact h.watch a x y k b
  refresh := h.refresh
  batch := by
    rintro a x y _ s ⟨k,b,_⟩
    exact h.batch a x y k s b

omit [Fintype I] in
theorem FixedRack.prefix {U : Type} {L : ℕ} (z : Pulse U) (f : U → Rack (Fin m) I K)
    (h : FixedRack r L (f z.val)) : FixedRack r L (Spiral.staged z f) where
  boot := by
    rintro x y _ ⟨k,b,_⟩
    exact h.boot x y k b
  watch := by
    rintro a x y _ ⟨k,b,_⟩
    exact h.watch a x y k b
  refresh := h.refresh
  batch := by
    rintro a x y _ s ⟨k,b,_⟩
    exact h.batch a x y k s b

end
end FastLDMI.FiniteCargo
