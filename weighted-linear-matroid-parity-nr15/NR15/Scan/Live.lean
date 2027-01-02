import NR15.Scan.Stable
import NR53.PinGuide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

open NR53.Skew NR53.Skew.Hubs
def nonzero (z : Front.Job F) := (combine z (info z) (point z)).1.2.1 ≠ 0

structure Sound (x : Front.Data F) : Prop where
  valid : x.1.2 ≤ x.1.1
  names : ∀ i < x.1.1, x.2.1 i < x.1.1 ∧ x.2.1 (x.2.1 i) = x.2.1 i
  active : ∀ k, k < count x → eligible x (course x k) (k % x.1.1) →
    nonzero (jobs x k (course x k))

theorem sound {U H : Type} [Fintype U] [Fintype H]
    {D : Family F (Fin n) U} {R : Hubs D H} (g : InputOK R x) : Sound x := by
  refine ⟨g.bound.trans_eq g.length.symm,?_,?_⟩
  · intro i h
    rw [g.length] at h
    let a : Fin n := ⟨i,h⟩
    rw [g.hub a,g.hub,R.own,g.length]
    exact ⟨Fin.isLt _,rfl⟩
  intro k l u
  have a : 0 < x.1.1 := Nat.pos_of_ne_zero fun e => by simp [count,e] at l
  obtain ⟨E,_⟩ := guided_scan g
  obtain ⟨s,h,p⟩ := trajectory g E (a.trans_eq g.length)
  let i : Fin n := ⟨k % x.1.1,(Nat.mod_lt k a).trans_eq g.length⟩
  have t : Inspect E x (course x k) (2+k) (s k) i :=
    ⟨g,p k,h.stable k,(permitted g (p k) i).mp u,Nat.le_add_right ..⟩
  obtain ⟨j,b,v⟩ := t.chosen
  have y := (t.state.united_live t.next v (R.ofAxis i)).mpr t.next.1.1
  change (combine (task x (course x k) (2+k) i) _ i.val).1.2.1 ≠ 0
  exact Nat.ne_of_gt ((Nat.lt_of_lt_of_eq (show 0 < _ from y) (t.combined b i).time.symm))

theorem course_flat (g : Fit x h σ) (t : k ≤ count x) :
    flat x σ (course x k) := by
  induction k with
  | zero => exact g.setup
  | succ k ih =>
    have a : 0 < x.1.1 := Nat.pos_of_ne_zero fun e => by simp [count,e] at t
    have y := ih (by omega)
    rw [course,scan,visit]
    split
    · exact g.write y _ (Nat.mod_lt k a)
    exact y


end NR15.Scan
