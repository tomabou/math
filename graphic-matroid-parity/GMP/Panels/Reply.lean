import GMP.Panels.Interface

/-!
# Checked scalar comparison, semantic proof

Different searches in this proof may use different orders, even if two
of the numerical columns happen to agree. No identity test on a column
is used by the program.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost UMP.Root

def free : Bool × ℕ := (false,0)
def exclude (a : Reply) : Bool × ℕ := (true,a.2.2.1)

namespace Lookup

variable {R : Type} {L : Lookup R} {u v : Reply} {j : ℕ} {a b z : R}

theorem Answers.free_cases (h : L.Answers j free u) :
    (u.1 = false ∧ L.front.Empty (L.column j)) ∨
    ∃ i, L.front.keep i = true ∧ L.column j i ≠ 0 ∧ u = L.report i := by
  rcases h with ⟨f,miss⟩ | ⟨i,ok,e⟩
  · exact Or.inl ⟨f,fun i hi => Classical.byContradiction fun ne => miss i ⟨hi,ne,by simp [free]⟩⟩
  · exact Or.inr ⟨i,ok.1,ok.2.1,e⟩

theorem Answers.except_cases (h : L.Answers j (exclude (L.report a)) u) :
    (u.1 = false ∧ L.front.On (L.column j) (L.front.tint a)) ∨
    ∃ i, L.front.keep i = true ∧ L.column j i ≠ 0 ∧ L.front.tint a ≠ L.front.tint i ∧
      u = L.report i := by
  rcases h with ⟨f,miss⟩ | ⟨i,ok,e⟩
  · refine Or.inl ⟨f,?_⟩
    intro i hi ne
    by_contra different
    exact miss i ⟨hi,ne,fun _ e => different (L.color_inj e)⟩
  · exact Or.inr ⟨i,ok.1,ok.2.1,fun eq => ok.2.2 rfl (congrArg L.color eq.symm),e⟩

private theorem outside_sound (ha : L.front.keep a = true) (hb : L.front.keep b = true)
    (hz : L.front.keep z = true) (hab : L.front.tint a = L.front.tint b)
    (hz' : L.front.tint a ≠ L.front.tint z) (ab : Cross L.c L.d a b)
    (nz : Incident L.c L.d z) :
    L.Sound (outside (L.report a) (L.report b) (L.report z)).1 := by
  have val : (dependent (L.report a) (L.report z)).1 = true ↔ ¬ Cross L.c L.d a z := by
    simp [dependent,report,isZero,fsub,fmul,Cross,sub_eq_zero]
  rw [outside,branch]
  by_cases dep : (dependent (L.report a) (L.report z)).1 = true
  · rw [ite_eq_left dep]
    have na := val.mp dep
    have cross : Cross L.c L.d b z :=
      of_not_not (fun no => tied_rows nz na (fun h => no h.flip) ab)
    exact ⟨.down b z,⟨⟨hb,hz,by rwa [← hab]⟩,cross⟩,rfl⟩
  · rw [ite_eq_right dep]
    exact ⟨.down a z,⟨⟨ha,hz,hz'⟩,of_not_not (fun no => dep (val.mpr no))⟩,rfl⟩


private theorem finish_sound (ha : L.front.keep a = true) (hb : L.front.keep b = true)
    (na : L.c a ≠ 0) (hd : L.front.Hit L.d) (ab : Cross L.c L.d a b)
    (hu : L.Answers 0 (exclude (L.report a)) u)
    (hv : L.Answers 1 (exclude (L.report a)) v) :
    L.Sound (finish (L.report a) (L.report b) u v).1 := by
  unfold finish
  by_cases same : L.tint a = L.tint b
  · have eq : L.front.tint a = L.front.tint b := L.color_inj same
    simp only [branch,Cost.eq,ret,report,← same,decide_true,ite_true]
    rcases hu.except_cases with ⟨f,onC⟩ | ⟨z,hz,nz,ne,rfl⟩
    · rw [f,ite_eq_right_of_eq_false _ _ (by decide)]
      rcases hv.except_cases with ⟨g,onD⟩ | ⟨z,hz,nz,ne,rfl⟩
      · rw [g,ite_eq_right_of_eq_false _ _ (by decide)]
        exact ⟨.mono (L.front.tint a),⟨⟨a,ha,na⟩,hd,onC,onD⟩,a,ha,rfl,na,rfl⟩
      · exact outside_sound ha hb hz eq ne ab (.inr nz)
    · exact outside_sound ha hb hz eq ne ab (.inl nz)
  · have ne : L.front.tint a ≠ L.front.tint b := fun e => same (congrArg L.color e)
    simp only [branch,Cost.eq,report,same,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨.down a b,⟨⟨ha,hb,ne⟩,ab⟩,rfl⟩

private theorem bit_eq : ∀ x y : Bit, x + y = 0 → x = y := by decide

private theorem bit_cross : ∀ x y a b : Bit, x ≠ 0 → y ≠ 0 → a + b ≠ 0 →
    x * b ≠ a * y := by decide

theorem decide_sound {p q e : Reply} (hp : L.Answers 0 free p) (hq : L.Answers 1 free q)
    (he : L.Answers 2 free e) (hu : L.Answers 0 (exclude p) u)
    (hv : L.Answers 1 (exclude p) v) : L.Sound (decideRows p q e u v).1 := by
  rcases hp.free_cases with ⟨f,miss⟩ | ⟨a,ha,na,rfl⟩
  · simp only [decideRows,branch,ret,f,Bool.false_eq_true,ite_false]
    exact ⟨.eraseLeft,miss,rfl⟩
  rcases hq.free_cases with ⟨f,miss⟩ | ⟨b,hb,nb,rfl⟩
  · simp only [decideRows,branch,ret,f,report,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨.eraseRight,miss,rfl⟩
  change L.c a ≠ 0 at na
  change L.d b ≠ 0 at nb
  rcases he.free_cases with ⟨f,miss⟩ | ⟨z,hz,nz,rfl⟩
  · simp only [decideRows,branch,ret,f,report,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨.equal,⟨⟨a,ha,na⟩,⟨b,hb,nb⟩,fun i hi => bit_eq _ _ (miss i hi)⟩,rfl⟩
  · change L.c z + L.d z ≠ 0 at nz
    change L.Sound (finish (L.report a)
      (second (L.report a) (L.report b) (L.report z)).1 u v).1
    by_cases zero : L.d a = 0
    · have cross : Cross L.c L.d a b := by
        unfold Cross
        rw [zero,mul_zero]
        exact mul_ne_zero na nb
      have sel : (second (L.report a) (L.report b) (L.report z)).1 = L.report b := by
        simp [second,branch,isZero,ret,report,zero]
      rw [sel]
      exact finish_sound ha hb na ⟨b,hb,nb⟩ cross hu hv
    · have cross : Cross L.c L.d a z := bit_cross _ _ _ _ na zero nz
      have sel : (second (L.report a) (L.report b) (L.report z)).1 = L.report z := by
        simp [second,branch,isZero,ret,report,zero]
      rw [sel]
      exact finish_sound ha hz na ⟨b,hb,nb⟩ cross hu hv

end Lookup
end GMP.Panels.Dispatch
