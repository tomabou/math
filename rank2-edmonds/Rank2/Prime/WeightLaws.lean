import Rank2.Prime.WeightBase

/-! The multiplicative and additive tests have a common group formulation. Recentring at a pivot preserves each equation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}
variable {A : Type} [AddCommGroup A] {e : A} {f : Fin m → Fin m → A}

structure Laws (r : Rule) (W : Cells m K) (e : A) (f : Fin m → Fin m → A) : Prop where
  twice : e + e = 0
  edge : ∀ ⦃i j⦄, Edge W i j → f i j - f j i = e
  line : ∀ ⦃i j k⦄, Far W i j → Far W i k → Edge W j k → f i j = f i k
  angle : ∀ ⦃i j k⦄, Eligible W i j k →
    (Valid r W i j k ↔ f k i - f k j + f j i - f i j = e)

def shift (W : Cells m K) (f : Fin m → Fin m → A) (u : Fin m → A)
    (i j : Fin m) := f i j - u i - (if Edge W i j then u j else 0)

def base (f : Fin m → Fin m → A) (v i : Fin m) := if i = v then 0 else f i v

theorem Laws.shifted (h : Laws r W e f) (hw : Standard W) (u : Fin m → A) :
    Laws r W e (shift W f u) := by
  refine ⟨h.twice,?_,?_,?_⟩
  · intro i j g
    rw [shift,shift,ite_eq_left g,ite_eq_left (hw.back g),←h.edge g]
    abel
  · intro i j k hn hn' g
    rw [shift,shift,ite_eq_right (show ¬Edge W i j from fun e' => e' hn.2),
      ite_eq_right (show ¬Edge W i k from fun e' => e' hn'.2),h.line hn hn' g]
  intro i j k he
  obtain ⟨hn,g,h'⟩ := he
  rw [h.angle ⟨hn,g,h'⟩]
  simp only [shift,ite_eq_left (hw.back g),ite_eq_left (hw.back h'),
    ite_eq_right (show ¬Edge W i j from fun e' => e' hn.2),
    ite_eq_right (show ¬Edge W j i from fun e' => e' (hw.noEdge hn.2))]
  abel

def Centered (f : Fin m → Fin m → A) (v : Fin m) := ∀ ⦃i⦄, i ≠ v → f i v = 0

theorem center (W : Cells m K) (f : Fin m → Fin m → A) (v : Fin m) :
    Centered (shift W f (base f v)) v := by
  intro i hi
  simp [shift,base,hi]

structure Normal (r : Rule) (W : Cells m K) (e : A) (f : Fin m → Fin m → A)
    (v : Fin m) : Prop extends Laws r W e f where
  ok : Standard W
  direct : Touch r W v
  fixed : Centered f v

theorem Standard_ne (hw : Standard W) (g : Edge W i j) : i ≠ j :=
  fun he => g (he ▸ hw.loop _)

namespace Normal
variable (h : Normal r W e f v)
include h

theorem back (g : Edge W i v) : f v i = e := by
  have he := h.edge (h.ok.back g)
  rwa [h.fixed (Standard_ne h.ok g),sub_zero] at he

theorem both (g : Edge W i v) (g' : Edge W j v) (hn : Far W i j) :
    f j i - f i j = e := by
  have he := h.angle (show Eligible W i j v from ⟨hn,g,g'⟩)
  have hh := he.mp ((valid ⟨hn,g,g'⟩).mp (h.direct i j).2)
  rwa [h.back g,h.back g',sub_self,zero_add] at hh

theorem distant (g : Edge W i v) (hn : Far W i j) (hn' : Far W j v) :
    f j i = 0 :=
  (h.line (h.ok.sym hn) hn' g).trans (h.fixed hn'.1)

theorem nearby (g : Edge W i v) (a : Edge W j i) (hn : Far W j v) :
    f i j = e - f v j ∧ f j i = -f v j := by
  have he := h.angle (show Eligible W j v i from ⟨hn,a,h.ok.back g⟩)
  have hh := he.mp ((valid ⟨hn,a,h.ok.back g⟩).mp (h.direct j i).1)
  rw [h.fixed (Standard_ne h.ok g),h.fixed hn.1,sub_zero,sub_zero] at hh
  have hi : f i j = e - f v j := eq_sub_of_add_eq hh
  refine ⟨hi,?_⟩
  have ha := h.edge a
  rw [hi] at ha
  have hb := sub_eq_iff_eq_add.mp ha
  rw [hb,sub_eq_add_neg,←add_assoc,h.twice,zero_add]

end Normal

end Weight

end Rank2.Prime
