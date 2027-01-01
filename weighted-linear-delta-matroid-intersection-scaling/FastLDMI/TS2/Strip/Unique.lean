import FastLDMI.TS2.Strip.Mesh

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}

theorem Mesh.same (a : Mesh p h B U s A m) (b : Mesh p h B U s R n) :
    A = R ∧ m = n := by
  revert R n
  refine Mesh.rec (motive_1 := fun s A m _ => ∀ {R n}, Mesh p h B U s R n → A = R ∧ m = n)
    (motive_2 := fun P L m _ => ∀ {M n}, Stem p h B U P M n → L = M ∧ m = n)
    ?_ ?_ ?_ ?_ ?_ a
  · intro _ _ r
    cases r with
    | empty => exact ⟨rfl,rfl⟩
    | pair e => simp at e
    | branch e => simp at e
  · intro s i j q e _ _ r
    cases r with
    | empty => simp at q
    | pair _ y =>
      rw [e] at y
      simp at y
      obtain ⟨rfl,rfl⟩ := y
      exact ⟨rfl,rfl⟩
    | branch u => omega
  · intro s P L x t q f _ ih _ _ r
    cases r with
    | empty => simp at q
    | pair u => omega
    | branch _ g v =>
      obtain ⟨rfl,rfl⟩ := f.same g
      obtain ⟨rfl,rfl⟩ := ih v
      exact ⟨rfl,rfl⟩
  · intro _ _ r; cases r;exact ⟨rfl,rfl⟩
  intro X A P L x t _ _ ih jh _ _ r
  cases r with
  | cons a b =>
    obtain ⟨rfl,rfl⟩ := ih a
    obtain ⟨rfl,rfl⟩ := jh b
    exact ⟨rfl,rfl⟩

theorem tiny_run (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V)
    (a : s.card = 2) : ∃ A m, Mesh p h B U s A m := by
  have v := length_order p.u s
  cases e : order p.u s with
  | nil => rw [e] at v;simp [a] at v
  | cons i l =>
    cases l with
    | nil => rw [e] at v;simp [a] at v
    | cons j l =>
      rw [e,a,List.length_cons,List.length_cons] at v
      have u : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      exact ⟨_,_,.pair a e⟩

end Strip

end
end FastLDMI.TS2
