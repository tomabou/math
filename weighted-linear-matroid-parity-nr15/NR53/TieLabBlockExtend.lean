import NR53.TieLabLocalPairing

/-! Leave an unobserved branch unchanged. External prices may differ on other parts of the forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}

theorem Shifted.still (a : Layout p S n) (σ : Fin n → ℤ) (u : Spin A₀)
    (v : Confined A₀ α.zone) (e : ∀ i ∈ α.zone, P i = Q i) :
    Shifted a α α P Q σ A₀ A₀ 1 1 (matrixForm Alt.zero) := by
  have z : physical (matrixForm Alt.zero) = (0 : Matrix (Fin n) (Fin n) F) := by
    ext i j;exact matrix_at (Alt.zero (F:=F)) i j
  have r := Motion.fixed (F:=F) α P σ
  have d : Motion α α P Q σ (1 : Matrix (Fin n) (Fin n) F) :=
    { r with price := fun i t j b => (r.price i t j b).trans_eq (e i t) }
  refine ⟨u,u,v,v,d,⟨isUnit_one,fun i j b => Or.inl (by simpa [Matrix.one_apply] using b)⟩,
    r.localize,by simp,?_,?_,?_,?_⟩
  · rw [z];intro i j h;exact (h rfl).elim
  · intro i j b
    rw [matrix_at] at b;exact (b rfl).elim
  · intro i j _
    rw [matrix_at];rfl
  rw [z,transport_one];simp [transport]

/-! Support and equality criteria for maps acting on one embedded piece. -/
section
variable {m : ℕ} [NeZero m] {e : Fin m ↪ Fin n}
  {k₀ j₀ : Fin m} {D₀ K₀ G₀ : Matrix (Fin m) (Fin m) F}
  {Q₀ R₀ : Form F (Fin m → F)}
  {T₀ T₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {η ζ : Spin.Structure (Fin m)}

theorem Inside.recover (u : Inside (Set.range e) K) (v : Inside (Set.range e) K')
    (r : K.submatrix e e = K'.submatrix e e) : K = K' := by
  ext i j
  by_cases a : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := a
    by_cases b : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := b
      exact congrArg (fun A => A i j) r
    rw [u.right b,v.right b]
  rw [u.left a,v.left a]

theorem Block.recover (u : Block (Set.range e) K) (v : Block (Set.range e) K')
    (r : K.submatrix e e = K'.submatrix e e) : K = K' := by
  have a : (K-1).submatrix e e = (K'-1).submatrix e e := by
    change K.submatrix e e - (1 : Matrix (Fin n) (Fin n) F).submatrix e e = K'.submatrix e e -
      (1 : Matrix (Fin n) (Fin n) F).submatrix e e
    rw [r]
  exact sub_left_inj.mp (Inside.recover u v a)

theorem Block.into (u : Block X G) (b : G i j ≠ 0) (h : j ∈ X) : i ∈ X :=
  (u.side b).elim (fun d => d.symm ▸ h) And.left

theorem Block.within (u : Block X G) (b : G i j ≠ 0) (h : i ∈ X) : j ∈ X :=
  (u.side b).elim (fun d => d ▸ h) And.right

theorem Block.support (u : Block X G) (v : Inside X K) : Inside X (G*K) := by
  intro i j h
  obtain ⟨k,a,b⟩ := mul_trace h
  exact ⟨u.into a (v _ _ b).1,(v _ _ b).2⟩

theorem Block.same (u : Block X G) (v : Block X D) : Block X (G*D) := by
  have e : G*D - 1 = G*(D-1)+(G-1) := by rw [Matrix.mul_sub,Matrix.mul_one];abel
  rw [Block,e]
  exact (u.support v).add u

theorem Block.stays (u : Block X G) (v : Inside X K) : Inside X (transport G K) := by
  intro i j h
  obtain ⟨k,l,b,c,d⟩ := transport_trace h
  exact ⟨u.into b (v _ _ d).1,u.into c (v _ _ d).2⟩

/-! A principal slice commutes with the supported products used by one child. -/
theorem Block.slice (u : Block (Set.range e) G) (K : Matrix (Fin n) (Fin n) F) :
    (G*K).submatrix e e = G.submatrix e e * K.submatrix e e := by
  ext i j
  rw [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro a h
    have b : G (e i) a = 0 := by
      by_contra t
      exact h (u.within t ⟨_,rfl⟩)
    rw [b,zero_mul]
  exact fun _ => rfl

theorem Block.congruent (u : Block (Set.range e) G) (K : Matrix (Fin n) (Fin n) F) :
    (transport G K).submatrix e e = transport (G.submatrix e e) (K.submatrix e e) := by
  have v := congrArg Matrix.transpose (u.slice (G*K)ᵀ)
  change ((G*(G*K)ᵀ)ᵀ).submatrix e e =
    (G.submatrix e e * ((G*K)ᵀ).submatrix e e)ᵀ at v
  rw [Matrix.transpose_mul G ((G*K)ᵀ),Matrix.transpose_transpose,
    Matrix.transpose_mul (G.submatrix e e)] at v
  change (G*K*Gᵀ).submatrix e e = (G*K).submatrix e e * (G.submatrix e e)ᵀ at v
  rw [transport,v,u.slice];rfl

theorem slice_id (e : Fin m ↪ Fin n) : (1 : Matrix (Fin n) (Fin n) F).submatrix e e = 1 := by
  ext i j
  simp [Matrix.one_apply,e.injective.eq_iff]

theorem Block.invertible (u : Block (Set.range e) G) (v : IsUnit (G.submatrix e e)) :
    IsUnit G := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y w
  have a (z : Fin n → F) : (G *ᵥ z) ∘ e = G.submatrix e e *ᵥ (z ∘ e) := by
    funext i
    rw [Function.comp_apply,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro j h
      have b : G (e i) j = 0 := by
        by_contra t
        exact h (u.within t ⟨_,rfl⟩)
      rw [b,zero_mul]
    exact fun _ => rfl
  have b := Matrix.mulVec_injective_iff_isUnit.mpr v
    ((a x).symm.trans ((congrArg (fun z => z ∘ e) w).trans (a y)))
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    exact congrFun b i
  have c : G i = (1 : Matrix (Fin n) (Fin n) F) i := funext (fun _ => u.outer (.inl h))
  have d := congrFun w i
  change G i ⬝ᵥ x = G i ⬝ᵥ y at d
  rw [c] at d
  change ((1 : Matrix (Fin n) (Fin n) F) *ᵥ x) i = (1 *ᵥ y) i at d
  rwa [Matrix.one_mulVec,Matrix.one_mulVec] at d

/-! The unique identity extension of a local matrix. -/
def spread (e : Fin m ↪ Fin n) (K : Matrix (Fin m) (Fin m) F) :=
  Matrix.of fun i j => Back.extend e (fun a => Back.extend e (K a) 0 j) 0 i

def inflate (e : Fin m ↪ Fin n) (G : Matrix (Fin m) (Fin m) F) := 1 + spread e (G-1)

theorem spread_inside (e : Fin m ↪ Fin n) (K : Matrix (Fin m) (Fin m) F) :
    Inside (Set.range e) (spread e K) := by
  intro i j h
  rw [spread,Matrix.of_apply] at h
  have a : i ∈ Set.range e := by
    by_contra t
    exact h (Back.outside _ _ _ t)
  refine ⟨a,?_⟩
  obtain ⟨k,rfl⟩ := a
  rw [Back.on_image] at h
  by_contra t
  exact h (Back.outside _ _ _ t)

theorem spread_slice (e : Fin m ↪ Fin n) (K : Matrix (Fin m) (Fin m) F) :
    (spread e K).submatrix e e = K := by
  ext i j
  rw [Matrix.submatrix_apply,spread,Matrix.of_apply,Back.on_image,Back.on_image]

theorem inflate_block (e : Fin m ↪ Fin n) (G : Matrix (Fin m) (Fin m) F) :
    Block (Set.range e) (inflate e G) := by
  rw [Block,inflate,add_sub_cancel_left]
  exact spread_inside _ _

theorem inflate_slice (e : Fin m ↪ Fin n) (G : Matrix (Fin m) (Fin m) F) :
    (inflate e G).submatrix e e = G := by
  change (1 : Matrix (Fin n) (Fin n) F).submatrix e e +
    (spread e (G-1)).submatrix e e = G
  rw [slice_id,spread_slice]
  abel

theorem inflate_at (e : Fin m ↪ Fin n) (G : Matrix (Fin m) (Fin m) F) (i j) :
    inflate e G (e i) (e j) = G i j :=
  congrArg (fun C => C i j) (inflate_slice e G)

end

end NR53.Repair.Actual.Forest
