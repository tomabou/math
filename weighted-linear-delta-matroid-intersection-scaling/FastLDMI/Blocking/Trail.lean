import FastLDMI.Blocking.Straight

/-!
The low-grade scan stores a single predecessor at every reached position.
The witness is listed here in reverse order of construction. Its end
position determines the complete interface to the upper graph.
-/

namespace FastLDMI.Blocking.Records
open LDMI Pf Finset
noncomputable section

variable {U K : Type} [Field K] [DecidableEq U]

inductive Trail (R : Records U K) : U → U → Finset U → Prop where
  | start (o : U) (lo : 2 * R.g o ≤ R.D) : Trail R o o ∅
  | step {o x u : U} {P : Finset U} (hx : x ∈ R.E) (g : R.g x = R.g o + 1)
      (edge : Edge R.A o (R.m x)) (next : Trail R x u P) :
      Trail R o u ({x,R.m x} ∪ P)

variable {R : Records U K} {P Q T : Finset U} {o u x y i : U} {t : ℤ}

theorem Trail.start_low (h : R.Trail o u P) : 2 * R.g o ≤ R.D := by
  induction h with
  | start _ lo => exact lo
  | step _ g _ _ ih => omega

theorem Trail.end_low (h : R.Trail o u P) : 2 * R.g u ≤ R.D := by
  induction h with
  | start _ lo => exact lo
  | step _ _ _ _ ih => exact ih

theorem Trail.order (h : R.Trail o u P) : R.g o ≤ R.g u := by
  induction h with
  | start => exact le_rfl
  | step _ g _ _ ih => omega

theorem Trail.join (h : R.Trail o u P) (k : R.Trail u x Q) :
    R.Trail o x (P ∪ Q) := by
  induction h with
  | start => simpa using k
  | step hx g edge _ ih => rw [union_assoc]; exact .step hx g edge (ih k)

theorem Trail.append (h : R.Trail o u P) (hx : x ∈ R.E)
    (g : R.g x = R.g u+1) (lo : 2*R.g x ≤ R.D) (edge : Edge R.A u (R.m x)) :
    R.Trail o x (P ∪ {x,R.m x}) :=
  h.join (by simpa using (Trail.step hx g edge (.start x lo)))

theorem Trail.last (h : R.Trail o u P) (gt : R.g o < R.g u) :
    u ∈ R.E ∧ ∃ v Q, R.Trail o v Q ∧ R.g u = R.g v+1 ∧ Edge R.A v (R.m u) ∧
      P = Q ∪ {u,R.m u} := by
  induction h with
  | start => omega
  | @step a b c L hb g e k ih =>
    by_cases z : R.g b < R.g c
    · obtain ⟨hc,v,Q,r,f,w,rfl⟩ := ih z
      exact ⟨hc,v,_,.step hb g e r,f,w,(union_assoc ..).symm⟩
    have eq : b = c ∧ L = ∅ := by
      cases k with
      | start => exact ⟨rfl,rfl⟩
      | step _ l _ next => have := next.order; omega
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨hb,a,_,.start a (by have := k.start_low; omega),g,e,by simp⟩

theorem Trail.level (h : R.Trail o u P) (eq : R.g o = R.g u) :
    o = u ∧ P = ∅ := by
  cases h with
  | start => exact ⟨rfl,rfl⟩
  | step _ g _ k => have := k.order; omega

variable [Fintype U]

theorem Trail.transport (h : R.Trail o u P) (k : R.tailGroup u Q)
    (nz : cof R.A (insert u Q) i ≠ 0) :
    R.tailGroup o (P ∪ Q) ∧
    Ray (cof R.A (insert o (P ∪ Q))) (cof R.A (insert u Q)) := by
  induction h with
  | start => rw [empty_union]; exact ⟨k,.refl _⟩
  | step hx g e l ih =>
    obtain ⟨grp,dir⟩ := ih k nz
    have a := (dir.ne _).mpr nz
    obtain ⟨s,f⟩ := straight l.start_low grp g hx e a
    rw [union_assoc]
    exact ⟨s,f.trans dir⟩

theorem Trail.direction (h : R.Trail o u P) :
    R.tailGroup o P ∧ Ray (cof R.A (insert o P)) (basis u) := by
  have nz : cof R.A (insert u ∅) u ≠ 0 := by simp [cof_singleton,basis]
  have tr := h.transport (R.empty _) nz
  simp [union_empty,cof_singleton] at tr
  exact tr

theorem Trail.turn (h : R.Trail o u P) (k : R.Gold t x y Q)
    (gu : R.g u = R.D-t) (e : Edge R.A u x ∨ Edge R.A u y) :
    R.tailGroup o (P ∪ Q) ∧ Ray (cof R.A (insert o (P ∪ Q))) (bend R.A u x y) := by
  have b := k.turn gu e
  have nz : ∃ i, cof R.A (insert u Q) i ≠ 0 := by
    rcases e with ex|ey
    · exact ⟨y,(b.ne _).mpr (by rw [bend_right k.ne]; exact ex)⟩
    exact ⟨x,(b.ne _).mpr (by rw [bend_left k.ne,neg_ne_zero]; exact ey)⟩
  obtain ⟨i,hi⟩ := nz
  have group : R.tailGroup u Q := by unfold tailGroup; rw [show R.D-R.g u = t from by omega]; exact k.group
  obtain ⟨z,d⟩ := h.transport group hi
  exact ⟨z,d.trans b⟩

end
end FastLDMI.Blocking.Records
