import NR15.Root.Transmit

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


abbrev Gate (I F : Type) := (I → F) × (I → F)
variable {L M D : List (Gate I F)}


def visit : List (Gate I F) → (I → F) → (I → F) → Gate I F
  | [], f, g => (f,g)
  | v::L, f, g => visit L v.2 (row f g v.1)

def probe (L : List (Gate I F)) (f g x y : I → F) :=
  det (visit L f g).1 (visit L f g).2 x y

def Miss (L : List (Gate I F)) (f g x y : I → F) :=
  ∀ M, M.Sublist L → probe M f g x y = 0

def Seen : List (Gate I F) → (I → F) → (I → F) → Prop
  | [], f, x => f ⬝ᵥ x ≠ 0
  | v::L, f, x => Seen L f x ∨ f ⬝ᵥ v.1 ≠ 0 ∧ Seen L v.2 x

theorem seen_sum (a : Seen L f x) (b : ¬Seen L g x) : Seen L (f+g) x := by
  induction L with
  | nil => simp [Seen,add_dotProduct] at *; grind
  | cons v L ih =>
    rw [Seen] at *
    rcases a with u|⟨n,m⟩
    · exact .inl (ih u (fun e => b (.inl e)))
    have u : g ⬝ᵥ v.1 = 0 := by_contra fun e => b (.inr ⟨e,m⟩)
    exact .inr ⟨by rwa [add_dotProduct,u,add_zero],m⟩

theorem seen_sub (a : Seen L f x) (b : ¬Seen L g x) (n : r ≠ 0) (s : F) :
    Seen L (r • f - s • g) x := by
  induction L with
  | nil =>
    simp [Seen] at a b
    simp [Seen,sub_dotProduct,smul_dotProduct,a,b,n]
  | cons v L ih =>
    rw [Seen] at *
    rcases a with u|⟨q,m⟩
    · exact .inl (ih u (fun e => b (.inl e)))
    have u : g ⬝ᵥ v.1 = 0 := by_contra fun e => b (.inr ⟨e,m⟩)
    exact .inr ⟨by simp [sub_dotProduct,smul_dotProduct,u,n,q],m⟩

theorem visit_append (L M : List (Gate I F)) (f g : I → F) :
    visit (L++M) f g = visit M (visit L f g).1 (visit L f g).2 := by
  induction L generalizing f g with
  | nil => rfl
  | cons v L ih => simp [visit,ih]

theorem probe_cons (L : List (Gate I F)) (f g x y z d : I → F) :
    probe ((z,d)::L) f g x y = probe L d (row f g z) x y := rfl

theorem probe_sub (L : List (Gate I F)) (f g x y z : I → F) (r s : F) :
    probe L f (r • g - s • z) x y = r*probe L f g x y - s*probe L f z x y := by
  induction L generalizing f g z with
  | nil =>
    simp only [probe,visit,det,sub_dotProduct,smul_dotProduct,smul_eq_mul]; ring
  | cons v L ih =>
    obtain ⟨w,u⟩ := v
    rw [probe_cons,probe_cons,probe_cons,show row f (r • g - s • z) w =
        r • row f g w - s • row f z w by
      ext i
      simp only [row,sub_dotProduct,smul_dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring]
    exact ih .. 

theorem probe_swap (L : List (Gate I F)) (f g x y : I → F) :
    probe L g f x y = -probe L f g x y := by
  cases L with
  | nil => exact exchange .. 
  | cons v L =>
    obtain ⟨w,u⟩ := v
    rw [probe_cons,probe_cons,show row g f w = (0:F) • row f g w - (1:F) • row f g w by
      simp [row],probe_sub,zero_mul,one_mul,zero_sub]

theorem probe_add (L : List (Gate I F)) (f g x y z : I → F) :
    probe L (f+z) g x y = probe L f g x y + probe L z g x y := by
  have a := probe_sub L g f x y z 1 (-1)
  simp only [one_smul,neg_smul,sub_neg_eq_add,one_mul,neg_mul] at a
  rw [probe_swap,a,probe_swap L f,probe_swap L z]
  ring

end NR15.Root.Flag
