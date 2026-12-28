import GMP.Panels.DecodeOutside

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

open Harmonic Matrix

variable {b₀ c₀ : Bit}


theorem exterior_dark (hi : h.family.keep k i) (live : h.Carrier C)
    (kill : h.Killed C) (zero : h.majorPart (h.exterior i C) = 0) (off : C (h.bud i) = 0)
    (x : Node n m) (out : x ∉ h.members i) (nz : C x ≠ 0) : h.isTip x := by
  have e : h.exterior i C x ≠ 0 := by rw [exterior,ite_eq_right out]; exact nz
  exact h.quiet_real (h.exterior_live i live) (h.exterior_killed hi kill off) zero e

theorem exterior_coordinates (hi : h.family.keep k i) (live : h.Carrier C) (kill : h.Killed C)
    (zero : h.majorPart (h.exterior i C) = 0)
    {f : Node n m × Node n m → Node n m} (ch : Charted (config G.matrix s) t h.code f)
    (v : Node n m) :
    h.coefficients (h.exterior i C) v = C (h.bud i) * atom (f (h.tip i,h.bud i)) v := by
  let E := h.exterior i C
  have dark (x : Node n m) (nz : E x ≠ 0) : ¬h.major x := by
    intro m
    apply nz
    exact (show h.majorPart E x = E x from ite_eq_left m).symm.trans (congrFun zero x)
  have lane (x : Node n m) : E x * glyph (h.code x) v =
      ∑ e ∈ t.dummy, Pf.contact t e.1 x * E x * atom (f e) v := by
    by_cases z : E x = 0
    · simp [z]
    rw [h.coordinates ch (h.exterior_live i live x z),ite_eq_right (dark x z),zero_add,mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  change ∑ x, E x * glyph (h.code x) v = _
  simp only [lane]
  rw [sum_comm]
  simp only [← sum_mul]
  change (∑ e ∈ t.dummy, face t (h.exterior i C) e.1 * atom (f e) v) = _
  rw [sum_eq_single_of_mem _ (h.split hi.1).1]
  · rw [h.outside_tip_reply hi kill (h.split hi.1).1,ite_eq_left rfl]
  intro e me ne
  rw [h.outside_tip_reply hi kill me,ite_eq_right ne,zero_mul]

end GMP.Panels.FrozenChart

