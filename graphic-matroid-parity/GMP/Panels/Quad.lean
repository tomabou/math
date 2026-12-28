import GMP.Panels.Board

/-!
# Four-row persistence expressed with numerical routes

Two new witnesses and the two old pivots give six old independent
pairs. Their two-by-two minors suffice to handle recombination of
the rows, even in a board enlarged by unused actual exits.
-/

namespace GMP.Panels.Board

open UMP.Root UMP.Profile UMP.Root.UnitStep

variable {R : Type} {B : Board R} {x y e f i j a b : R}

theorem Possible.up (c : Cross (B.A i) (B.A j) a b) (h : B.Possible a b) :
    B.Possible i j := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,.up c r⟩

theorem Possible.swap (h : B.Possible i j) : B.Possible j i := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,r.reverse⟩

theorem Possible.level (h : B.Possible i j) : B.level i = B.level j := by
  obtain ⟨_,r⟩ := h
  exact r.length.1.trans r.length.2.symm

theorem tied (h : ¬ B.Possible i j) (pair : B.Possible a b) :
    B.A i a * B.A j b = B.A i b * B.A j a :=
  Classical.byContradiction fun ne => h (pair.up ne)

structure Quad (B : Board R) (a b e f : R) : Prop where
  pair : B.Possible a b
  pivot : B.Possible e f
  ae : B.Possible a e
  af : B.Possible a f
  be : B.Possible b e
  bf : B.Possible b f

namespace Quad

variable {p : Pivot R Bit} (q : B.Quad a b p.e p.f)

include q

theorem old (cross : Cross (p.update (B.A i)) (p.update (B.A j)) a b) :
    B.Possible i j := by
  by_contra bad
  apply cross
  apply p.mixBoth
  rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl)
  · exact tied bad q.pair
  · exact tied bad q.ae
  · exact tied bad q.af
  · exact tied bad q.be.swap
  · rfl
  · exact tied bad q.pivot
  · exact tied bad q.bf.swap
  · exact tied bad q.pivot.swap
  · rfl

theorem contact (nz : p.update (B.A i) a ≠ 0 ∨ p.update (B.A i) b ≠ 0)
    (hit : B.A j p.e ≠ 0 ∨ B.A j p.f ≠ 0)
    (killed : ∀ t, p.update (B.A j) t = 0) :
    B.Possible i j := by
  by_contra bad
  have kill (t : R) (l : B.Possible t p.e) (r : B.Possible t p.f) :
      p.update (B.A i) t = 0 := by
    rcases hit with left|right
    · apply mul_right_cancel₀ left
      rw [p.mix (tied bad l) rfl (tied bad q.pivot.swap),killed,mul_zero,zero_mul]
    · apply mul_right_cancel₀ right
      rw [p.mix (tied bad r) (tied bad q.pivot) rfl,killed,mul_zero,zero_mul]
  exact nz.elim (· (kill a q.ae q.af)) (· (kill b q.be q.bf))

theorem previous (cross : Cross (p.update (B.A i)) (p.update (B.A j)) a b)
    (left : B.A x = p.v) (right : B.A y = p.w) :
    B.Quad i j x y := by
  have picked : Cross (B.A x) (B.A y) p.e p.f := left.symm ▸ right.symm ▸ p.ok
  have incidentX : B.A x p.e ≠ 0 ∨ B.A x p.f ≠ 0 := by
    by_cases h : B.A x p.e = 0
    · exact .inr (fun g => picked (by rw [h,g,zero_mul,zero_mul]))
    exact .inl h
  have incidentY : B.A y p.e ≠ 0 ∨ B.A y p.f ≠ 0 := by
    by_cases h : B.A y p.e = 0
    · exact .inr (fun g => picked (by rw [h,g,mul_zero,mul_zero]))
    exact .inl h
  have hitI : p.update (B.A i) a ≠ 0 ∨ p.update (B.A i) b ≠ 0 := by
    by_cases h : p.update (B.A i) a = 0
    · exact .inr (fun g => cross (by rw [h,g,zero_mul,zero_mul]))
    exact .inl h
  have hitJ : p.update (B.A j) a ≠ 0 ∨ p.update (B.A j) b ≠ 0 := by
    by_cases h : p.update (B.A j) a = 0
    · exact .inr (fun g => cross (by rw [h,g,mul_zero,mul_zero]))
    exact .inl h
  have kx : ∀ t, p.update (B.A x) t = 0 := by rw [left]; exact p.killV
  have ky : ∀ t, p.update (B.A y) t = 0 := by rw [right]; exact p.killW
  exact ⟨q.old cross,q.pivot.up picked,q.contact hitI incidentX kx,
    q.contact hitI incidentY ky,q.contact hitJ incidentX kx,q.contact hitJ incidentY ky⟩

end Quad
end GMP.Panels.Board
