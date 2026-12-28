import GMP.Panels.Schedule.TraceRows
import GMP.Panels.Schedule.Tags
import GMP.Shell.Decode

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

attribute [local irreducible] charts pack

open Commit


open Stack GMP.Shell.Tape

variable {b : Mask} {u : Fin m}

theorem tag_toggle (fit : b.size = m) (r : Row n m) :
    flag (toggle h.pack.1.2.1 b r.val) u.val =
      if h.tag r = u.val then !(flag b u.val) else flag b u.val := by
  by_cases e : h.tag r = u.val
  · rw [ite_eq_left e]
    unfold tag at e
    simp only [toggle,fit,GMP.Shell.Tape.flag,Array.getElem?_setIfInBounds,e,
      ite_eq_left u.isLt,ite_true,Option.getD_some]
  rw [ite_eq_right e]
  unfold tag at e
  simp only [toggle,fit,GMP.Shell.Tape.flag,Array.getElem?_setIfInBounds,ite_eq_right e]

theorem play_tag {xs : List (Row n m)} (fit : b.size = m)
    (distinct : xs.Nodup) (one : ∀ r ∈ xs, ∀ w ∈ xs, h.tag r = u.val → h.tag w = u.val → r = w) :
    flag (play h.pack.1.2.1 b xs) u.val =
      if ∃ r ∈ xs, h.tag r = u.val then !(flag b u.val) else flag b u.val := by
  induction xs generalizing b with
  | nil => simp [play]
  | cons i xs ih =>
    obtain ⟨missing,nodup⟩ := List.nodup_cons.mp distinct
    have small : ∀ r ∈ xs, ∀ w ∈ xs, h.tag r = u.val → h.tag w = u.val → r = w :=
      fun r mr w mw => one r (List.mem_cons_of_mem i mr) w (List.mem_cons_of_mem i mw)
    rw [play_cons,ih ((toggle_size _ _ _).trans fit) nodup small,h.tag_toggle fit]
    by_cases hit : h.tag i = u.val
    · have no : ¬∃ r ∈ xs, h.tag r = u.val := by
        rintro ⟨r,mem,e⟩
        have eq := one i (by simp) r (List.mem_cons_of_mem i mem) hit e
        exact missing (eq ▸ mem)
      rw [ite_eq_left hit,ite_eq_right no,ite_eq_left ⟨i,by simp,hit⟩]
    simp [hit]

end GMP.Panels.FrozenChart
