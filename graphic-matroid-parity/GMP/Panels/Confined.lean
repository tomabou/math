import GMP.Panels.Reply

/-!
# Avoiding the sum of a private and an ordinary column

When one column is confined, any two nonzero witnesses with
different colors, one for each column, give a nonsingular minor.
A second witness for the right column may then stand in the
third reply cell of the five-call controller.
-/

namespace GMP.Panels.Dispatch.Lookup

open GMP.Cost UMP.Root

variable {R : Type} {L : Lookup R} {a b z : R} {u v : Reply}

theorem Verified.single {j : ℕ} {ban : Bool × ℕ} (h : L.Verified j ban u)
    (lt : j < 2) : L.Answers j ban u :=
  h.resolve_right fun e => lt.ne e.1

theorem Confined.cross (h : L.Confined) (ha : L.front.keep a = true)
    (hb : L.front.keep b = true) (ne : L.front.tint a ≠ L.front.tint b)
    (nz : L.c a ≠ 0) (other : L.d b ≠ 0) : Cross L.c L.d a b := by
  have off : L.c b = 0 ∨ L.d a = 0 := by
    obtain ⟨d,c|c⟩ := h
    · exact .inl (Classical.byContradiction fun v => ne ((c a ha nz).trans (c b hb v).symm))
    · exact .inr (Classical.byContradiction fun v => ne ((c a ha v).trans (c b hb other).symm))
  unfold Cross
  rcases off with e|e
  · rw [e,zero_mul]; exact mul_ne_zero nz other
  · rw [e,mul_zero]; exact mul_ne_zero nz other

theorem Confined.outside (h : L.Confined) (ha : L.front.keep a = true)
    (hb : L.front.keep b = true) (hz : L.front.keep z = true)
    (na : L.c a ≠ 0) (nb : L.d b ≠ 0) (nz : L.c z ≠ 0 ∨ L.d z ≠ 0)
    (same : L.front.tint a = L.front.tint b) (diff : L.front.tint a ≠ L.front.tint z) :
    L.Sound (Dispatch.outside (L.report a) (L.report b) (L.report z)).1 := by
  have diff' : L.front.tint b ≠ L.front.tint z := by rwa [← same]
  have any : Cross L.c L.d a z ∨ Cross L.c L.d b z :=
    nz.elim (fun left => .inr (h.cross hz hb diff'.symm left nb).flip)
      (fun right => .inl (h.cross ha hz diff na right))
  have dep : (dependent (L.report a) (L.report z)).1 = true ↔ ¬ Cross L.c L.d a z := by
    simp [dependent,report,isZero,fsub,fmul,Cross,sub_eq_zero]
  simp only [Dispatch.outside,branch]
  split
  · next e => exact ⟨.down b z,⟨⟨hb,hz,diff'⟩,any.resolve_left (dep.mp e)⟩,rfl⟩
  · next e => exact ⟨.down a z,⟨⟨ha,hz,diff⟩,of_not_not (fun bad => e (dep.mpr bad))⟩,rfl⟩

theorem Confined.finish (h : L.Confined) (ha : L.front.keep a = true)
    (hb : L.front.keep b = true) (na : L.c a ≠ 0) (nb : L.d b ≠ 0)
    (hu : L.Answers 0 (exclude (L.report a)) u) (hv : L.Answers 1 (exclude (L.report a)) v) :
    L.Sound (Dispatch.finish (L.report a) (L.report b) u v).1 := by
  unfold Dispatch.finish
  by_cases eq : L.tint a = L.tint b
  · have same : L.front.tint a = L.front.tint b := L.color_inj eq
    simp only [branch,Cost.eq,ret,report,← eq,decide_true,ite_true]
    rcases hu.except_cases with ⟨f,miss⟩ | ⟨z,hz,nz,ne,rfl⟩
    · rw [f,ite_eq_right_of_eq_false _ _ (by decide)]
      rcases hv.except_cases with ⟨g,off⟩ | ⟨z,hz,nz,ne,rfl⟩
      · rw [g,ite_eq_right_of_eq_false _ _ (by decide)]
        exact ⟨.mono (L.front.tint a),⟨⟨a,ha,na⟩,⟨b,hb,nb⟩,miss,off⟩,a,ha,rfl,na,rfl⟩
      · exact h.outside ha hb hz na nb (.inr nz) same ne
    · exact h.outside ha hb hz na nb (.inl nz) same ne
  · have diff : L.front.tint a ≠ L.front.tint b := fun e => eq (congrArg L.color e)
    simp only [branch,Cost.eq,report,eq,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨.down a b,⟨⟨ha,hb,diff⟩,h.cross ha hb diff na nb⟩,rfl⟩

theorem verified_sound {p q e : Reply} (hp : L.Verified 0 free p)
    (hq : L.Verified 1 free q) (he : L.Verified 2 free e)
    (hu : L.Verified 0 (exclude p) u) (hv : L.Verified 1 (exclude p) v) :
    L.Sound (decideRows p q e u v).1 := by
  replace hp := hp.single (by decide)
  replace hq := hq.single (by decide)
  replace hu := hu.single (by decide)
  replace hv := hv.single (by decide)
  rcases he with sum|⟨_,h,other⟩
  · exact decide_sound hp hq sum hu hv
  rcases hp.free_cases with ⟨f,miss⟩|⟨a,ha,na,rfl⟩
  · simp only [decideRows,branch,ret,f,Bool.false_eq_true,ite_false]
    exact ⟨.eraseLeft,miss,rfl⟩
  rcases hq.free_cases with ⟨f,miss⟩|⟨b,hb,nb,rfl⟩
  · simp only [decideRows,branch,ret,f,report,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨.eraseRight,miss,rfl⟩
  rcases other.free_cases with ⟨_,miss⟩|⟨z,hz,nz,rfl⟩
  · exact False.elim (nb (miss _ hb))
  change L.Sound (Dispatch.finish (L.report a)
    (second (L.report a) (L.report b) (L.report z)).1 u v).1
  simp only [second,branch,ret]
  split
  · exact h.finish ha hb na nb hu hv
  · exact h.finish ha hz na nz hu hv

end GMP.Panels.Dispatch.Lookup
