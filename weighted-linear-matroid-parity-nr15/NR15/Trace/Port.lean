import NR53.TrailReset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phys Matrix Finset Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c x y : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {d : ℕ}
  {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {m : V → F}
  {M : Matrix I I F → Matrix I I F} {T : Board F I E V}

/-! Read the full graph of a skew form at the ports, including
the actual scalar coefficients. Only the input on the two ends of
each auxiliary pair is existentially quantified. -/
def Through (N : Names I E V) (K : Matrix V V F) (x y : I → F) :=
  ∃ z : V → F, (∀ i, z (N.first i) = x i) ∧
    (∀ i, (K *ᵥ z) (N.first i) = y i) ∧ (∀ e b, (K *ᵥ z) (N.extra e b) = 0)

def Carries (T : Board F I E V) (B : Matrix I I F) (x y : I → F) :=
  Through T.names (T.mat + plug T.port B) x y

theorem start (s w : I → ℤ) (B : Matrix I I F) (x : I → F) :
    Carries (Board.initial F s w) B x (B *ᵥ x) := by
  have e : plug (Function.Embedding.refl I) B = B := by
    ext i k
    exact plug_at (f := Function.Embedding.refl I) i k
  change Through _ (0 + plug (Function.Embedding.refl I) B) _ _
  rw [zero_add,e]
  exact ⟨x,fun _ => rfl,fun _ => rfl,fun e => e.elim⟩

theorem Carries.install (u : Carries T (A+B) x y) :
    Carries (T.install A) B x y := by
  change Through T.names (T.mat + plug T.port A + plug T.port B) x y
  rwa [add_assoc,← plug_sum]

theorem Through.grow {N : Names I E V} {K : Matrix V V F} {b c : V → F}
    (u : Through N (K + biv b c) x y) :
    Through N.grow (stopper K b c) x y := by
  obtain ⟨z,zi,zo,zq⟩ := u
  refine ⟨Skew.cons (b ⬝ᵥ z) (Skew.cons (-(c ⬝ᵥ z)) z),zi,?_⟩
  rw [stopper_action,neg_add_cancel,sub_self,neg_smul,sub_neg_eq_add,add_sub_assoc,
      ← biv_action,← add_mulVec]
  refine ⟨zo,?_⟩
  rintro (_|e) (_|_) <;> first | rfl | exact zq e _

theorem Carries.build (u : Carries T (singleShear j c B) x y) (g : Alt B)
    (s p : I → ℤ) (a : I → I) (d : ℕ) :
    Carries (T.build s p a j c d) B x y := by
  change Through T.names.grow (Skew.attach T.mat T.port j c + plug (promote T.port j) B) _ _
  rw [attach_plug g]
  apply Through.grow
  unfold Carries at u
  rwa [split_single g,plug_sum,plug_biv,← add_assoc] at u

/-! Action on vectors and covectors of one elementary change. -/
def shear (j : I) (c x : I → F) := x + (c ⬝ᵥ x) • axis F j
def dual (j : I) (c y : I → F) := y - y j • c

theorem shear_action (g : Alt B) (j : I) (c x : I → F) :
    (singleShear j c B *ᵥ x) =
      (B *ᵥ shear j c x) + (B *ᵥ shear j c x) j • c := by
  ext i
  rw [Board.shear_action,shear,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
      Pi.add_apply,Pi.smul_apply,Pi.add_apply,Pi.smul_apply]
  simp only [mulVec,dot_axis,smul_eq_mul,g.diagonal]
  ring

theorem pull_action (g : Alt B) (zero : c j = 0) (x : I → F) :
    B *ᵥ shear j c x = dual j c (singleShear j c B *ᵥ x) := by
  rw [shear_action g,dual,Pi.add_apply,Pi.smul_apply,zero,smul_zero,add_zero,
    add_sub_cancel_right]

end NR15.Trace
