import NR15.Trace.Port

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

theorem shear_at (j i : I) (c x : I → F) :
    shear j c x i = x i + if i = j then c ⬝ᵥ x else 0 := by
  by_cases h : i = j <;> simp [shear,axis,h]

theorem dual_at (j i : I) (c y : I → F) :
    dual j c y i = y i - y j * c i := rfl

theorem shifted_form (T : Board F I E V) (u : Alt T.mat) (zero : c j = 0) :
    singleShear (T.port j) (embed T.port c) (T.shifted j c + plug T.port B) =
    T.mat + plug T.port (singleShear j c B) := by
  rw [Board.shear_sum,Board.plug_shear]
  have f : embed T.port c (T.port j) = 0 := (embed_at T.port.injective c j).trans zero
  unfold Board.shifted
  have s : Alt T.mat → singleShear (T.port j) (embed T.port c)
      (singleShear (T.port j) (-embed T.port c) T.mat) = T.mat := by
    intro v
    simpa only [neg_neg] using Board.undo_shear (j:=T.port j)
      (c:= -embed T.port c) v (by rw [Pi.neg_apply,f,neg_zero])
  rw [s u]

theorem shifted_action {z : V → F} (u : Alt T.mat) (g : Alt B) (zero : c j = 0) :
    (T.shifted j c + plug T.port B) *ᵥ shear (T.port j) (embed T.port c) z =
    dual (T.port j) (embed T.port c) ((T.mat + plug T.port (singleShear j c B)) *ᵥ z) := by
  have v : Alt (T.shifted j c + plug T.port B) :=
    (Board.single_alt u _ _).add (g.plug T.port)
  have f : embed T.port c (T.port j) = 0 := (embed_at T.port.injective c j).trans zero
  rw [pull_action v f,shifted_form _ u zero]

theorem Carries.reuse {e : E} (u : Carries T (singleShear j c B) x y)
    (v : Alt T.mat) (g : Alt B) (zero : c j = 0)
    (r : T.port j = T.names.extra e false) (d : ℕ) :
    Carries (T.reuse j c e d) B x y := by
  obtain ⟨z,zi,zo,zq⟩ := u
  change Through T.names (T.shifted j c + plug T.port B) x y
  refine ⟨shear (T.port j) (embed T.port c) z,?_,?_⟩
  · intro i
    rw [shear_at,zi,ite_eq_right,add_zero]
    simp [r,Names.first,Names.extra]
  rw [shifted_action v g zero,r]
  constructor
  · intro i
    rw [dual_at,zq,zero_mul,sub_zero,zo]
  intro l b
  rw [dual_at,zq,zq,zero_mul,sub_zero]

theorem Carries.reset (u : Carries T (singleShear j c B) x y)
    (v : T.Sound D s w root a p M) (q : T.SimplePart root a s j)
    (g : Alt B) (zero : c j = 0) (locality : ∀ i, c i ≠ 0 → a i = a j) (d : ℕ) :
    Carries (T.reset a j d) B (shear j c x) (dual j c y) := by
  obtain ⟨z,zi,zo,zq⟩ := u
  have r := q.port v (i:=j) rfl
  have ec : embed T.port c = embed T.names.first c := by
    apply sum_congr rfl
    intro i _
    by_cases h : c i = 0
    · simp [h]
    rw [q.port v (locality i h)]
  have f : Function.Injective T.names.first :=
    fun _ _ e => Sum.inl.inj (T.names.injective e)
  change Through T.names (T.mat + plug T.port B) _ _
  refine ⟨shear (T.port j) (embed T.port c) z,?_,?_⟩
  · intro i
    rw [shear_at,shear_at,r,zi,ec,dotProduct_comm (embed _ _),dot_embed,
      show z ∘ T.names.first = x from funext zi,dotProduct_comm]
    simp only [f.eq_iff]
  have eq := shifted_action (z:=z) v.fits.alt g zero
  rw [q.same_mat v] at eq
  rw [eq,r,ec]
  constructor
  · intro i
    rw [dual_at,dual_at,zo,zo,embed_at f]
  intro l b
  have h : ∀ i, T.names.extra l b ≠ T.names.first i := by
    simp [Names.extra,Names.first]
  rw [dual_at,zq,embed_out h,mul_zero,sub_zero]

end NR15.Trace
