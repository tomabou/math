import GMP.Panels.AncestryEuler

/-!
# Invariants of the first and second visits
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

variable {F : Tree} {a : Tiles} {t : Token} {x y i : ℕ}

structure Progress (F : Tree) (a : Tiles) (i : ℕ) : Prop where
  size : a.size = F.size
  started : ∀ x < F.size, F.start x < i →
    F.Owns x (tile a x).1 ∧ (tile a x).2.1 = F.start x
  finished : ∀ x < F.size, F.stop x < i → (tile a x).2.2 = F.stop x

theorem Progress.beginning (F : Tree) : Progress F (Array.replicate F.size emptyTile) 0 :=
  ⟨Array.size_replicate,by simp,by simp⟩

theorem stamp_at (size : a.size = F.size) (valid : t.2 < F.size) :
    tile (stamp F a t i) t.2 = note F a t i := by
  have h := valid.trans_eq size.symm
  simp [tile,stamp,Array.setIfInBounds,h]

theorem stamp_other (other : t.2 ≠ y) :
    tile (stamp F a t i) y = tile a y := by
  simp [tile,stamp,other]

theorem at_time (valid : t.2 < F.size) (when_ : F.tour.idxOf t = i) :
    F.tour[i]? = some t := by
  have mem : t ∈ F.tour := Tree.mem_tour.mpr valid
  subst i
  exact List.getElem?_idxOf mem

theorem Progress.started_now (h : Progress F a i) (valid : x < F.size)
    (time : F.start x = i) :
    F.Owns x (note F a (true,x) i).1 ∧ (note F a (true,x) i).2.1 = F.start x := by
  refine ⟨?_,time.symm⟩
  by_cases e : x = 0
  · subst x
    simp [Tree.Owns,note,F.fixed]
  have step := F.edge (y := x) (by omega) valid
  have prev := h.started _ step.left (step.before.trans_eq time)
  exact prev.1.step step

theorem Progress.step (h : Progress F a i) (valid : t.2 < F.size)
    (time : F.tour.idxOf t = i) : Progress F (stamp F a t i) (i+1) := by
  have here := at_time valid time
  refine ⟨Array.size_setIfInBounds.trans h.size,?_,?_⟩
  · intro y hy before
    by_cases eq : t.2 = y
    · subst y
      rw [stamp_at h.size valid]
      obtain ⟨side,x⟩ := t
      cases side with
      | true => exact h.started_now valid time
      | false => exact h.started _ valid ((F.bounds valid).1.trans_eq time)
    rw [stamp_other eq]
    apply h.started _ hy
    by_contra! bad
    have e : F.start y = i := by omega
    have g := at_time (t := (true,y)) (F := F) hy e
    exact eq (congrArg Prod.snd (Option.some.inj (here.symm.trans g)))
  · intro y hy before
    by_cases eq : t.2 = y
    · subst y
      rw [stamp_at h.size valid]
      obtain ⟨side,x⟩ := t
      cases side with
      | false => exact time.symm
      | true =>
        have f : F.start x = i := time
        have g : F.stop x < i+1 := before
        have b : F.start x < F.stop x := (F.bounds valid).1
        omega
    rw [stamp_other eq]
    apply h.finished _ hy
    by_contra! bad
    have e : F.stop y = i := by omega
    have g := at_time (t := (false,y)) (F := F) hy e
    exact eq (congrArg Prod.snd (Option.some.inj (here.symm.trans g)))

end GMP.Panels.Ancestry
