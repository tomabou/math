import GMP.Panels.FrozenTop
import UMP.HIFragCoherent

/-!
# Entrance and suffix of an exterior shell

Simplicity prevents a return to the shell after leaving it.
The stored predecessor path is exactly the prefix before the bud.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Search.Names UMP.HI.Config

theorem tail_here {V : Type} {state : State V Bit} {b x : V} {p q : List V}
    (w : Walk state (p ++ b :: q)) (nd : (p ++ b :: q).Nodup)
    (last : (p ++ b :: q).getLast? = some x)
    (same : state.block x = b) :
    ∀ y ∈ q, state.block y = b ∧ y ≠ b := by
  intro y hy
  have miss := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  refine ⟨?_,fun e => miss (e ▸ hy)⟩
  by_contra ne
  obtain ⟨l,r,eq⟩ := List.append_of_mem hy
  have shape : p ++ b :: q = (p ++ b :: l) ++ y :: r := by simp [eq]
  rw [shape] at w nd last
  rw [List.getLast?_append_of_ne_nil _ (by simp)] at last
  have mx : x ∈ r := (List.mem_cons.mp (List.mem_of_getLast? last)).resolve_left
    (fun e => ne (e ▸ same))
  have away : state.block x ∉ (p ++ b :: l) ++ [y] :=
    w.noReturn nd mx (fun e => ne (e.trans same))
  rw [same] at away
  exact away (by simp)

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

def stem (i : ℕ) := t.path (t.parent (h.bud i))

theorem parent_label (hi : h.Outer i) : t.labeled (t.parent (h.bud i)) = true :=
  (history_core _ h.ok).ord.pred _ (h.pending hi).1.1

theorem entrance (hi : h.Outer i) (mx : x ∈ h.members i) :
    ∃ q, t.path x = h.stem i ++ h.bud i :: q ∧
      (∀ y ∈ h.stem i, y ∉ h.members i) ∧ (∀ y ∈ q, y ∈ h.members i) := by
  have lab := h.frame.date.covered _ (h.frame.date.member hi.1.1) _ mx
  have f := h.ok.2.2.1
  have w := f.walks.path _ lab
  have nd := f.simple _ lab
  have last := List.getLast?_eq_some_iff.mpr (f.walks.ends _ lab)
  have on := (h.mem_top hi).mp mx
  have m := (w.closed (f.walks.last lab)).1
  rw [on.1] at m
  obtain ⟨q,eq⟩ := h.ok.1.1.entry.path _ lab _ (h.pending hi).1 m
  refine ⟨q,eq,?_,?_⟩
  · intro y hy mem
    have off := f.split_blocks lab eq (h.pending hi).1.2 hy List.mem_cons_self
    exact off (((h.mem_top hi).mp mem).1.trans (h.isBlock hi).1.symm)
  · rw [eq] at w nd last
    exact fun y hy => (h.mem_top hi).mpr (tail_here w nd last on.1 y hy)

end GMP.Panels.FrozenChart

