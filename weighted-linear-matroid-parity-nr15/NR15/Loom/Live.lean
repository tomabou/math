import NR15.Loom.Layout

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

theorem valid (p : k < size (layout n m f h)) :
    live n m f h (index (layout n m f h) k).1 (index (layout n m f h) k).2 := by
  let a := enumerate (skip f h) n
  let b := enumerate (skip f h) m
  change k < m*a.1 + b.1*n at p
  unfold index
  split
  next t =>
    change k < m*a.1 at t
    obtain ⟨u,w⟩ := sides t
    have d := (enumerate_spec (skip f h) n).valid _ w
    exact ⟨u,d.1,Or.inr (by simpa [skip] using! d.2)⟩
  next t =>
    change ¬ k < m*a.1 at t
    obtain ⟨u,w⟩ := sides (show k - m*a.1 < b.1*n by omega)
    have d := (enumerate_spec (skip f h) m).valid _ u
    exact ⟨d.1,w,Or.inl (by simpa [skip] using! d.2)⟩

theorem covered (p : live n m f h i j) : enumerated (layout n m f h) i j := by
  let a := enumerate (skip f h) n
  let b := enumerate (skip f h) m
  change ∃ k < m*a.1+b.1*n,
    (if k < m*a.1 then (k/a.1,a.2 (k%a.1)) else
      (b.2 ((k-m*a.1)/n),(k-m*a.1)%n)) = (i,j)
  rcases p with ⟨u,v,w|w⟩
  · obtain ⟨r,t,e⟩ := (enumerate_spec (skip f h) m).all i u (by simp [skip,w])
    change b.2 r = i at e
    obtain ⟨l,g,d⟩ := product t v
    refine ⟨m*a.1+(j+n*r),Nat.add_lt_add_left l _,?_⟩
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right ..)),Nat.add_sub_cancel_left,g,d,e]
  obtain ⟨r,t,e⟩ := (enumerate_spec (skip f h) n).all j v (by simp [skip,w])
  change a.2 r = j at e
  change r < a.1 at t
  obtain ⟨l,g,d⟩ := product u t
  exact ⟨r+a.1*i,l.trans_le (Nat.le_add_right ..),by rw [ite_eq_left l,g,d,e]⟩


end NR15.Loom
