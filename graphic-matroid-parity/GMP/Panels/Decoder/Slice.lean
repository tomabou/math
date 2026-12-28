import GMP.Panels.Decoder.Pins

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Stroke

open GMP.Tour
variable (S : Stroke p)


namespace Pins

variable {S} (B : Pins S)

noncomputable def fragment : Fragment p where
  tree := S.tree
  T := B.forest
  D := B.extra
  atlas := S.atlas
  dropT := fun i h => by simp [forest,h]
  dropD := fun i h => by simp [extra,h]
  verticesT := by
    intro i
    cases h : S.tree i
    · exact by simp [forest,h,Active]
    simpa only [forest,h,ite_true] using
      And.intro (show Active S.tree i.succ from .inr ⟨i,h,rfl⟩) (B.start i).1
  verticesD := by
    intro i
    cases h : S.tree i
    · simpa only [extra,h,Bool.false_eq_true,ite_false] using
        And.intro (B.start i).1 (B.stop i).1
    exact by simp [extra,h,Active]
  connected := by
    rintro d flat v (rfl|⟨i,t,rfl⟩)
    · rfl
    exact B.ancestry d flat i t
  root := S.root
  zero := S.zero
  unit := B.unit

theorem field (i j : Fin p) : B.fragment.F i j =
    if S.tree j then 0 else S.bit i (S.lo j) + S.bit i (S.hi j) := by
  change grad B.extra (fun v => S.atlas v i) j = _
  cases h : S.tree j <;> simp [grad,extra,h,(B.start j).2,(B.stop j).2,bit]

theorem no_row (off : S.tree x = false) (j : Fin p) : B.fragment.F x j = 0 := by
  simp [B.field,bit,inside,off]

theorem no_col (on : S.tree y = true) (i : Fin p) : B.fragment.F i y = 0 := by
  simp [B.field,on]

end Pins

end Stroke

end GMP.Panels.Decoder

