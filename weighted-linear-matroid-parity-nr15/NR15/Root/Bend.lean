import NR15.Root.Trail

/-! Stack update under one contraction, independent of the choice
of the surviving label. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Trail
open NR53 NR15.Run NR15.Run.Forest Finset
variable {I : Type} [Fintype I] [DecidableEq I] {e : I → ℕ} {s : Trail}
  {k l u m : ℕ} {r : Mem ℕ}

def Endpoints (s : Trail) (k l : ℕ) :=
  (k = s.1.top ∧ l = s.down.1.top) ∨ (l = s.1.top ∧ k = s.down.1.top)

theorem Endpoints.symm (p : Endpoints s k l) : Endpoints s l k := Or.symm p
theorem Endpoints.side (p : Endpoints s k l) : k = s.1.top ∨ k = s.down.1.top := by
  rcases p with h|h
  · exact Or.inl h.1
  exact Or.inr h.2

theorem Endpoints.isRoot (p : Endpoints s k l) (c : Clean e r s) (n : 2 ≤ s.1.1) :
    root e r k :=
  p.side.elim (fun h => h.symm ▸ c.top (by omega))
    (fun h => h.symm ▸ c.down.top (by simp; omega))

theorem Endpoints.ne (p : Endpoints s k l) (c : Clean e r s) (n : 2 ≤ s.1.1) :
    k ≠ l := by
  have d : s.1.top ≠ s.down.1.top :=
    c.neq (k:=s.1.1-1) (l:=s.1.1-1-1) (by omega) (by omega) (by omega)
  unfold Endpoints at p
  grind

theorem Endpoints.earlier (p : Endpoints s k l) (c : Clean e r s)
    (v : u < s.1.1-2) : s.1.2 u ≠ k := by
  rcases p.side with h|h <;> rw [h]
  · exact c.neq (l:=s.1.1-1) (by omega) (by omega) (by omega)
  exact c.neq (l:=s.1.1-1-1) (by omega) (by omega) (by omega)

theorem Endpoints.clear (p : Endpoints s k l) (c : Clean e r s) :
    s.down.down.2 k = 0 := by
  by_contra v
  obtain ⟨b,h⟩ := c.down.down.stored k v
  simp only [down_len] at b
  exact p.earlier c (u:=s.down.down.2 k-1) (by omega) h

theorem Endpoints.clean (p : Endpoints s k l) (c : Clean e r s) (n : 2 ≤ s.1.1) :
    Clean e (redirect r l k) (s.fold k) := by
  have m := p.isRoot c n
  have u := p.ne c n
  have v : Clean e (redirect r l k) s.down.down := by
    refine ⟨?_,c.down.down.inverse,c.down.down.stored⟩
    intro i h
    exact (redirected m.2 u).mpr ⟨c.down.down.active _ h,p.symm.earlier c
      (by simp only [down_len] at h; omega)⟩
  exact v.up ((redirected m.2 u).mpr ⟨m,u⟩) (p.clear c)

@[simp] theorem fold_len (s : Trail) (k : ℕ) :
    (fold s k).1.1 = s.1.1-2+1 := by simp [fold,Nat.sub_sub]

@[simp] theorem fold_top (s : Trail) (k : ℕ) : (fold s k).1.top = k := by
  simp [fold]

theorem fold_low (s : Trail) (k : ℕ) (h : u < s.1.1-2) : (fold s k).1.2 u = s.1.2 u :=
  up_low s.down.down k (by simpa [Nat.sub_sub])

theorem Clean.cycle (h : Clean e r s) (_n : 0 < s.1.1) (f : s.2 k ≠ 0)
    (v : s.1.top ≠ k) : s.2 k < s.1.1 := by
  obtain ⟨a,b⟩ := h.stored k f
  exact a.lt_of_ne (fun e => v (by rw [e] at b; exact b))

end NR15.Root.DNS.Trail
