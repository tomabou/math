import GMP.Panels.FrozenLines
import GMP.Panels.FragmentSplit

/-!
# The canonical arm of a scanned position

The suffix following the bud has a rigid cover leaving the scanned
endpoint free. Any other live endpoint it can expose is no later.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

structure Arm (i : ℕ) (x : Node n m) (q : List (Node n m)) : Prop where
  start : h.Outer i
  member : x ∈ h.members i
  scan : t.Listed x
  eq : t.path x = h.stem i ++ h.bud i :: q
  outside : ∀ y ∈ h.stem i, y ∉ h.members i
  inside : ∀ y ∈ q, y ∈ h.members i
  nodup : q.Nodup
  endpt : x ∈ q
  shield : Shields t (h.bud i :: q)
  cover : HasCover t.A (q.toFinset.erase x)
  rigid : Rigid t (q.toFinset.erase x)
  earlier : ∀ y ∈ q, t.retired y = false → HasCover t.A (q.toFinset.erase y) →
    (config G.matrix s).rank t y ≤ (config G.matrix s).rank t x

theorem arm (hi : h.Outer i) (mx : x ∈ h.members i) (scan : t.Listed x) :
    ∃ q, h.Arm i x q := by
  let c := config G.matrix s
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have bank : c.Bank := Reverse.setup_bank (Nat.le_add_right _ n)
  have ne : ∀ y ∈ c.input, c.mate y ≠ y :=
    fun y hy => (Reverse.setup_lines.distinct y hy).symm
  have lx := GMP.Search.Change.listed_label h.ok scan
  have core := history_core _ h.ok
  have nd := h.ok.2.2.1.simple _ lx
  have live := (State.LiveSlots.trace bank ne tr).1
  have parts := ArmParts.trace bank ne tr
  have seals := ArmSeals.trace bank ne tr
  have all := terminals_trace bank ne Reverse.setup_lines.inv
    (Reverse.input_stage h.hs (2*m+n)) tr
  obtain ⟨_,path⟩ := all.split core lx (live _ scan)
  obtain ⟨q,eq,pre,post⟩ := h.entrance hi mx
  have mb : h.bud i ∈ t.path x := by rw [eq]; simp
  obtain ⟨_,tail⟩ := Fragment.cut path parts (h.pending hi).1.2 mb nd
  have shield := (Shielded.trace bank tr).cut (TipPaths.trace bank tr)
    h.ok.2.2.1 lx (h.pending hi).1.2 mb
  rw [eq] at nd
  rw [eq,suffix_of_simple nd] at tail shield
  have simple := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  have wired := Wired.trace bank tr
  have route := wired _ lx
  rw [eq] at route
  obtain ⟨p,bound,coupled⟩ := (route.split (wired _ (h.parent_label hi))).2
  refine ⟨q,hi,mx,scan,eq,pre,post,simple,by simp [bound],shield,?_,
    (tail.segments parts seals simple).erase core,?_⟩
  · rw [bound] at simple ⊢
    obtain ⟨sm,_,away⟩ := List.nodup_append.mp simple
    have off : x ∉ p.toFinset :=
      fun mem => away _ (List.mem_toFinset.mp mem) _ List.mem_cons_self rfl
    simpa [off] using path_cover coupled sm
  · exact fun y mem ly => Fragment.earlier tail parts seals core simple ly mem

end GMP.Panels.FrozenChart
