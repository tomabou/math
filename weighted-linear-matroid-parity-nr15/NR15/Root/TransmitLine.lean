import NR15.Root.Signal

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


theorem probe_zero (L : List (Gate I F)) (f x y : I → F) : probe L f 0 x y = 0 := by
  simpa using probe_sub L f f x y f 0 0

theorem probe_same (L : List (Gate I F)) (f x y : I → F) : probe L f f x y = 0 := by
  cases L with
  | nil => exact sub_self _
  | cons v L =>
    obtain ⟨u,v⟩ := v
    rw [probe_cons,show row f f u = 0 by rw [row,sub_self],probe_zero]

theorem miss_cons : Miss ((z,d)::L) f g x y ↔
    Miss L f g x y ∧ Miss L d (row f g z) x y := by
  constructor
  · exact fun a => ⟨fun _ u => a _ (.cons _ u),fun _ u => a _ (.cons_cons _ u)⟩
  rintro ⟨a,b⟩ M m
  cases m with
  | cons _ t => exact a _ t
  | cons_cons _ t => exact b _ t

theorem miss_nil : Miss [] f g x y ↔ det f g x y = 0 :=
  ⟨fun t => t _ (.refl _),fun t M h => by rw [List.sublist_nil.mp h]; exact t⟩

theorem Miss.swap (v : Miss L f g x y) : Miss L g f x y :=
  fun _ m => by rw [probe_swap,v _ m,neg_zero]

theorem Miss.flip (v : Miss L f g x y) : Miss L f g y x :=
  fun _ m => by rw [probe,Flag.flip,show det _ _ x y = 0 from v _ m,neg_zero]

theorem Miss.add (a : Miss L f d x y) (b : Miss L g d x y) : Miss L (f+g) d x y :=
  fun _ m => by rw [probe_add,a _ m,b _ m,add_zero]

theorem Miss.subtract (a : Miss L (f+g) d x y) (b : Miss L g d x y) : Miss L f d x y := by
  intro M t
  have y := a M t
  rwa [probe_add,b M t,add_zero] at y

theorem miss_row (a : f ⬝ᵥ z ≠ 0) :
    Miss L f (row f g z) x y ↔ Miss L f g x y := by
  simp only [Miss,row,probe_sub,probe_same,mul_zero,sub_zero,mul_eq_zero,a,false_or]

def Passing (L : List (Gate I F)) :=
  ∀ {x y z f g : I → F}, Seen L f y ∨ Seen L g y →
    Miss L f g x y → Miss L f g z y → Miss L f g x z

theorem Passing.fork (t : Passing L)
    (u : Seen L f y ∨ Seen L g y ∨ Seen L d y)
    (i : Miss L f d x y) (j : Miss L f d z y)
    (m : Miss L g d x y) (n : Miss L g d z y) : Miss L f d x z := by
  by_cases r : Seen L f y
  · exact t (.inl r) i j
  by_cases s : Seen L d y
  · exact t (.inr s) i j
  have b : Seen L g y := (u.resolve_left r).resolve_right s
  have c := seen_sum b r
  rw [add_comm] at c
  exact (t (.inl c) (i.add m) (j.add n)).subtract (t (.inl b) m n)

theorem Passing.next (t : Passing L) (a : f ⬝ᵥ w ≠ 0)
    (u : Seen ((w,d)::L) f y ∨ Seen ((w,d)::L) g y)
    (i : Miss ((w,d)::L) f g x y) (j : Miss ((w,d)::L) f g z y) :
    Miss ((w,d)::L) f g x z := by
  obtain ⟨i,m⟩ := miss_cons.mp i
  obtain ⟨j,n⟩ := miss_cons.mp j
  have v := (miss_row a).mpr i
  have b := (miss_row a).mpr j
  have h : Seen L f y ∨ Seen L d y ∨ Seen L (row f g w) y := by
    by_cases p : Seen L f y
    · exact .inl p
    rw [Seen,Seen] at u
    rcases u with (c|c)|(c|c)
    · exact (p c).elim
    · exact .inr (.inl c.2)
    · exact .inr (.inr (seen_sub c p a _))
    exact .inr (.inl c.2)
  exact miss_cons.mpr ⟨(miss_row a).mp (t.fork h v b m n),
    t.fork (or_left_comm.mp h) m n v b⟩

theorem Passing.cons (t : Passing L) (w d : I → F) : Passing ((w,d)::L) := by
  intro x y z f g u i j
  by_cases a : f ⬝ᵥ w = 0
  · by_cases b : g ⬝ᵥ w = 0
    · rw [Seen,Seen] at u
      simp only [a,b,ne_eq,not_true_eq_false,false_and,or_false] at u
      exact miss_cons.mpr ⟨t u (miss_cons.mp i).1 (miss_cons.mp j).1,
        fun M _ => by rw [row,a,b,zero_smul,zero_smul,sub_self,probe_zero]⟩
    exact (t.next b u.symm i.swap j.swap).swap
  exact t.next a u i j

end NR15.Root.Flag
