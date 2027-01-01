import FastLDMI.Arms.TJ.Shield.Frame

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

theorem dot_drop (D : Finset V) (r x : V → K) : r ⬝ᵥ drop D x = drop D r ⬝ᵥ x := by
  apply sum_congr rfl
  intro i _
  by_cases b : i ∈ D <;> simp [drop,b]

theorem blank_drop (D : Finset V) (r : V → K) : blank D (drop D r) :=
  fun _ m => if_pos m

theorem drop_eq (b : blank D r) : drop D r = r := by
  ext i
  by_cases m : i ∈ D
  · simp [drop,m,b _ m]
  exact if_neg m

theorem drop_dead (e : Supp D x) : drop D x = 0 := by
  ext i
  by_cases m : i ∈ D
  · exact if_pos m
  simp [drop,m,e _ m]

theorem drop_supp (D : Finset V) (u : Supp s x) : Supp s (drop D x) :=
  fun i m => by simp [drop,u _ m]

theorem drop_mono (D : Finset V) (u : Mono s Q x) : Mono s Q (drop D x) := by
  have b (i : V) (e : drop D x i ≠ 0) : x i ≠ 0 :=
    fun h => e (by simp [drop,h])
  exact fun i m n j a e => u i m (b _ n) j a (b _ e)

theorem project_dot (r : V → K) (D : Finset V) (F : TF.Book V K n) (i : Fin n) :
    r ⬝ᵥ (project D F).arm i = drop D r ⬝ᵥ F.arm i := dot_drop ..

theorem Repair.mask (a : Repair s D F G u) (r : V → K) (i : Fin n) :
    r ⬝ᵥ (project D G).arm i =
      if u i.val then 0 else drop D r ⬝ᵥ F.arm i := by
  rw [project_dot]
  split
  next e => exact vanish (blank_drop _ _) (a.zero _ e)
  next e => rw [a.same i (Bool.eq_false_iff.mpr e)]

theorem projected (a : F.Rule h B A) (z : blank D A.normal) (i : Fin n) :
    A.inside ((project D F).arm i) :=
  ⟨drop_supp _ (a.inside i).1,by rw [project_dot,drop_eq z,(a.inside i).2]⟩

theorem unit_blank (h : i ∉ D) : blank D (Star.unitVec K i) := by
  intro j m
  have g : j ≠ i := fun y => h (y ▸ m)
  simp [g]

end Shield

end
end FastLDMI.Arms.TJ
