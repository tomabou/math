import NR15.Root.TiltPass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


/-- The dual row for one selected input. -/
structure Needle (V : Finset ℕ) (A : Columns F) (a b : Col F)
    (P : Finset ℕ) (j : ℕ) (x : Col F) : Prop where
  col : j ∈ P ∩ V
  value : read P x (A j) = 1
  other : ∀ l ∈ P ∩ V, l ≠ j → read P x (A l) = 0
  first : read P x a = 0
  second : read P x b = 0

theorem needle (w : Pair V A a b P) (s : j ∈ P ∩ V) : ∃ x, Needle V A a b P j x := by
  obtain ⟨x,u,r,t⟩ := w.interpolate (Pi.single j 1) 0 0
  exact ⟨x,s,by rw [u _ s,Pi.single_eq_same],
    fun l v n => (u l v).trans (Pi.single_eq_of_ne n _),r,t⟩

theorem read_out (P : Finset ℕ) (x y c : Col F) (r : F) :
    read P (x - r • y) c = read P x c - r * read P y c := by
  simp only [DP.read,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
    mul_sum,mul_assoc]

theorem Needle.use (u : Needle V A a b P j x) (w : Pair V A a b P)
    (o : ∀ l ∈ P ∩ V, l ≠ j → read P y (A l) = 0)
    (v : read P y a = 0) (t : read P y b = 0)
    (d : read P y c = 0) (n : read P x c ≠ 0) : Vanish P y := by
  let r := read P y (A j)
  have h := w.inject (y - r • x) (by
    intro i m
    rw [read_out]
    by_cases s : i = j
    · rw [s,u.value,mul_one]; exact sub_self _
    rw [u.other _ m s,o _ m s,mul_zero,sub_zero]) (by
    rw [read_out,u.first,v,mul_zero,sub_zero]) (by
    rw [read_out,u.second,t,mul_zero,sub_zero])
  have e := h.left c
  rw [read_out,d,zero_sub,neg_eq_zero] at e
  rwa [(mul_eq_zero.mp e).resolve_right n,zero_smul,sub_zero] at h

end NR15.Root.Tilt
