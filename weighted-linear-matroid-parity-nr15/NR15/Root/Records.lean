import NR15.Root.Lamps

/-! Full outgoing incidence certificate from a rectangular pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}

variable {flag : Bool} {w : ℕ}

theorem bounds {r t : ℕ} (h : r ≤ n) (v : t < n*r) :
    (pair flag n t).1 < n ∧ (pair flag n t).2 < n := by
  have p : 0 < n := by by_contra! k; simp [show n = 0 by omega] at v
  have s := Nat.mod_lt t p
  have e : t / n < n := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm])) h
  cases flag <;> simp [pair,s,e]

theorem in_range {r b a : ℕ} (p : a < n) (q : b < r) :
    ∃ t < n*r, t % n = a ∧ t / n = b := by
  refine ⟨a+n*b,?_,?_,?_⟩
  · have m := Nat.mul_le_mul_left n q
    rw [Nat.mul_succ] at m
    omega
  · simp [Nat.mod_eq_of_lt p]
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt p),Nat.div_eq_of_lt p,zero_add]

theorem sound (a : InputOK R x) (z : Shows (x,u) g)
    (r : record (x,u) flag w ≠ 0) :
    ∃ i j : Fin n, Throw g i j ∧ (g.point i).val = w := by
  obtain ⟨t,h,b,q⟩ := bucket_iff.mp r
  change t < x.1.1*x.1.2 at h
  rw [a.length] at h
  obtain ⟨m,l⟩ := bounds (flag:=flag) a.bound h
  let i : Fin n := ⟨_,m⟩
  let j : Fin n := ⟨_,l⟩
  change lamp (x,u) (pair flag x.1.1 t).1 (pair flag x.1.1 t).2 = true at b
  change markAt (x,u) (pair flag x.1.1 t).1 = w at q
  rw [a.length] at b q
  exact ⟨i,j,(flash a z).mp b,(z.pin i).symm.trans q⟩

theorem emit (a : InputOK R x) (z : Shows (x,u) g) (h : Throw g i j) :
    record (x,u) false (g.point i).val ≠ 0 ∨ record (x,u) true (g.point i).val ≠ 0 := by
  obtain ⟨b,v⟩ := a.mono
  have d := colored_contact a.color v h.2.2
  have e : i.val < x.1.2 ∨ j.val < x.1.2 := by
    by_contra! k
    simp [side,Nat.not_lt_of_le k.1,Nat.not_lt_of_le k.2] at d
  have hit (flag : Bool) (t : ℕ) (v : t < n*x.1.2)
      (p : pair flag n t = (i.val,j.val)) :
      record (x,u) flag (g.point i).val ≠ 0 := by
    apply bucket_iff.mpr
    refine ⟨t,?_,?_,?_⟩ <;> simp only [a.length,p]
    · exact v
    · exact (flash a z).mpr h
    · exact z.pin i
  rcases e with e|e
  · obtain ⟨t,l,y,r⟩ := in_range j.isLt e
    exact Or.inr (hit _ t l (by simp [pair,y,r]))
  obtain ⟨t,l,y,r⟩ := in_range i.isLt e
  exact Or.inl (hit _ t l (by simp [pair,y,r]))
end NR15.Root.Path
