import GMP.Panels.ResidueBand

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}


open UMP.Root UMP.Root.UnitStep


variable {k : ℕ} {L : X → ℕ} {p q : Half k → X}


variable {d : Fin (k+1)} {x y : X} {l r : Bit}

theorem Bands.out (b : Bands A L p q) (eq : L y = d.val) (i : Day k)
    (e : A (Sum.elim p q i) y ≠ 0) : ∃ j, i = .inl (j,d) := by
  have g := b.grade _ _ e
  rcases i with ⟨a,i⟩|⟨a,i⟩
  · rw [Sum.elim_inl,b.high,eq] at g
    have id : i = d := Fin.ext (by dsimp at g; omega)
    exact ⟨a,by rw [id]⟩
  rw [Sum.elim_inr,b.low,eq] at g
  dsimp at g
  omega

theorem Bands.transform (b : Bands A L p q) (reg : sections A p q) (eq : L y = d.val)
    (combine : ∀ a, A (p (a,d)) y =
      l * A (p (a,d)) (q (0,d)) + r * A (p (a,d)) (q (1,d))) (x : X) :
    after A (Sum.elim p q) x y =
      A x y - l * A x (q (0,d)) - r * A x (q (1,d)) := by
  apply sub_two (b.regular.mpr reg) (.inr (0,d)) (.inr (1,d)) y l r _ x
  intro i
  by_cases t : ∃ j, i = .inl (j,d)
  · obtain ⟨j,rfl⟩ := t
    exact combine j
  have nil {w : X} (g : L w = d.val) : A (Sum.elim p q i) w = 0 :=
    of_not_not (mt (b.out g i) t)
  rw [nil eq,Sum.elim_inr,Sum.elim_inr,nil (b.low (0,d)),nil (b.low (1,d)),
    mul_zero,mul_zero,zero_add]

theorem Bands.pivot {R : Type} (b : Bands A L p q) (reg : sections A p q)
    (eq : L y = d.val) (a : Pivot R Bit) (j : R)
    (vj : a.v j = A (p (0,d)) y) (wj : a.w j = A (p (1,d)) y)
    (ve : a.v a.e = A (p (0,d)) (q (0,d))) (we : a.w a.e = A (p (1,d)) (q (0,d)))
    (vf : a.v a.f = A (p (0,d)) (q (1,d))) (wf : a.w a.f = A (p (1,d)) (q (1,d)))
    (c : R → Bit) (entry : c j = A x y)
    (ce : c a.e = A x (q (0,d))) (cf : c a.f = A x (q (1,d))) :
    after A (Sum.elim p q) x y = a.update c j := by
  rw [Pivot.update,entry,ce,cf]
  apply b.transform reg eq
  intro i
  fin_cases i
  · have e := a.killV j
    rw [Pivot.update,sub_sub,sub_eq_zero,vj,ve,vf] at e
    exact e
  have e := a.killW j
  rw [Pivot.update,sub_sub,sub_eq_zero,wj,we,wf] at e
  exact e

end GMP.Panels.Residue
