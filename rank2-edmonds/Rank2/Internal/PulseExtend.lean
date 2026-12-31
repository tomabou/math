import Rank2.Internal.PulsePair

/-! Scalar extension and comparison of nonzero supports. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}

def lift (g : K →+* L) (W : Cells m K) : Cells m L := fun i j => (W i j).map g

theorem lift_cells (g : K →+* L) (F G : Frames m K) (C : Mid m K) :
    cells (mapFrames g F) (C.map g) (mapFrames g G) = lift g (cells F C G) := by
  funext i j; exact cells_map g

theorem lift_standard (g : K →+* L) (hw : Standard W) : Standard (lift g W) := by
  refine ⟨fun i => congrArg g (hw.pivot i),?_,?_,?_,?_,?_⟩
  · intro i; simp [lift,hw.clean]
  · intro i; simp [lift,hw.loop]
  · intro i j; simp [lift,hw.skew i j]
  · intro i j h
    exact congrArg g (hw.rev i j (by simpa [lift] using h))
  · intro i j h
    exact (congrArg g (hw.opp i j (by simpa [lift] using h))).trans (map_neg g _)

theorem lift_vanishes (g : K →+* L) {t} (hv : Vanishes a C b (Support.all m) t) :
    Vanishes (a.map g) (C.map g) (b.map g) (Support.all m) 0 := by
  apply vanishes_of_test
  intro T _ f y hy U hu
  exact hv.test (f.comp g) y hy hu

theorem lift_silent (g : K →+* L) (hw : Silent W (Support.all m)) :
    Silent (lift g W) (Support.all m) := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  exact ⟨lift_standard g hw.standard,_,_,_,_,_,_,hf.map g,lift_vanishes g hv,
    (lift_cells g F G C).trans (congrArg _ he)⟩

theorem lift_H (g : K →+* L) (W : Cells m K) (i j) :
    H (lift g W) i j = g (H W i j) := rfl

theorem lift_gap (g : K →+* L) (W : Cells m K) (i j) :
    gap (lift g W) i j = g (gap W i j) := (map_sub g _ _).symm

theorem lift_edge (g : K →+* L) (W : Cells m K) : Edge (lift g W) = Edge W := by
  ext i j; simp [Edge,lift_H]

theorem lift_far (g : K →+* L) (W : Cells m K) : Far (lift g W) = Far W := by
  ext i j; simp [Far,lift_H]

theorem lift_positive (g : K →+* L) (W : Cells m K) :
    Positive (lift g W) = Positive W := by
  ext i; simp [Positive,lift_gap]

theorem lift_full (g : K →+* L) (W : Cells m K) : Full (lift g W) ↔ Full W := by
  simp [Full,lift_far,lift_gap]

theorem lift_half (g : K →+* L) (W : Cells m K) : Half (lift g W) ↔ Half W := by
  constructor
  · intro h
    have ha := h.separated
    have hb := h.on
    rw [lift_edge,lift_positive] at ha
    refine ⟨ha,?_⟩
    rw [lift_far,lift_positive] at hb
    intro i j hn hu; simpa [lift_gap] using hb hn hu
  · intro h
    constructor
    · rw [lift_edge,lift_positive]
      exact h.separated
    · rw [lift_far,lift_positive]
      intro i j hn hu; simpa [lift_gap] using h.on hn hu

structure Includes (W : Cells m K) (D : Cells m L) : Prop where
  edge : ∀ ⦃i j⦄, Edge W i j → Edge D i j
  gap : ∀ ⦃i j⦄, gap W i j ≠ 0 → gap D i j ≠ 0

theorem to_lift (g : K →+* L) (W : Cells m K) : Includes W (lift g W) := by
  constructor
  · rw [lift_edge]; exact fun _ _ h => h
  · intro i j h; simpa [lift_gap] using h

theorem of_lift (g : K →+* L) (W : Cells m K) : Includes (lift g W) W := by
  constructor
  · rw [lift_edge]; exact fun _ _ h => h
  · intro i j h; simpa [lift_gap] using h

theorem Includes.trans {M : Type} [Field M] {Y : Cells m M}
    (h : Includes W D) (h' : Includes D Y) : Includes W Y :=
  ⟨fun _ _ e => h'.edge (h.edge e),fun _ _ e => h'.gap (h.gap e)⟩

theorem Includes.full (hd : Standard D)
    (h : Includes W D) (hf : Full W) : Edge D = Edge W ∧ Full D := by
  refine ⟨?_,fun i j h' => h.gap (hf ⟨h'.1,?_⟩)⟩
  · ext i j; refine ⟨?_,fun e => h.edge e⟩
    intro e he
    have hn : Far W i j := ⟨fun eq => e (by rw [eq]; exact hd.diag _),he⟩
    exact h.gap (hf hn) (hd.nogap e)
  · by_contra h''; exact h.edge h'' h'.2

end Rank2.Internal.Pulse
