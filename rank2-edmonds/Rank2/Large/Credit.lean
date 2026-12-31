import Rank2.Large.Supply

/-! Certificates for a single level. Inactive groups contribute
all unit-coordinate equations, so no future generator can use a
removed variable. Active groups contribute their local annihilator. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer Pencil
variable {m a : ℕ} {K J I : Type} [Field K] [Fintype J] [Fintype I]
  {G S : Finset (Fin m)} {C Z Z' : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {V W : Submodule K (Line m → K)}
  {L : Matrix I (Line m) K} {p : Zones (Fin m)} {i : Fin m} {e : Epoch m J K}

def Prior (p : Zones (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Z : Matrix (Line m) (Line m) K) :=
  ∀ i, if i ∈ p.active then Paid (ann Z) (p.group i) C R Z
       else Rows (proj K (p.group i)) (ann Z)

structure Credit (p : Zones (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Z : Matrix (Line m) (Line m) K)
    (L : Matrix I (Line m) K) (V : Submodule K (Line m → K)) (i : Fin m) : Prop where
  paid : i ∈ p.active → Paid V (p.group i) C R Z
  silent : i ∉ p.active → Rows (proj K (p.group i)) V
  left : Rows (L*proj K (p.group i)) V

omit [Fintype J] in
theorem Prior.zero (p : Zones (Fin m)) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) : Prior p C R 0 := by
  intro i
  rw [ann,Matrix.transpose_zero,mulVecLin_zero,LinearMap.ker_zero]
  split
  · exact fun _ _ _ _ => le_top
  · exact le_top

omit [Fintype J] in
theorem Prior.active (h : Prior p C R Z) (hi : i ∈ p.active) :
    Paid (ann Z) (p.group i) C R Z := by
  simpa only [hi,↓reduceIte] using h i

omit [Fintype J] in
theorem Prior.gone (h : Prior p C R Z) (hi : i ∉ p.active) :
    Rows (proj K (p.group i)) (ann Z) := by
  simpa only [hi,↓reduceIte] using h i

omit [Fintype J] in
theorem Credit.grow (h : Credit p C R Z L V i) (hv : V ≤ W) : Credit p C R Z L W i :=
  ⟨fun hi => (h.paid hi).grow hv,fun hi => (h.silent hi).mono hv,h.left.mono hv⟩

theorem Prior.next (h : ∀ i, Credit p C R Z L V i) (hv : V ≤ ann Z) (hz : ann Z' = V) :
    Prior p C R Z' := by
  intro i
  split
  · rename_i hi
    exact ((h i).paid hi).enlarged (hz.le.trans hv) |>.grow hz.ge
  · rename_i hi; exact ((h i).silent hi).mono hz.ge

omit [Fintype J] in
theorem Credit.pass {X Y : Matrix (Line G.card) (Line G.card) K}
    (hg : G = p.group i) (hi : i ∈ p.active)
    (ht : Reach.TestMatrix (localM G C) (axis K G * supply G C R Z) Y)
    (hx : X.mulVecLin.range = ann Y) (hl : L * (axis K G)ᵀ * Y = 0) :
    Credit p C R Z L (pushSpace G X) i := by
  subst G
  have hp := Paid.of_test ht hx
  exact ⟨fun _ => hp,fun hn => (hn hi).elim,hp _ _ (passive_short.mpr ((ht _ _).mp hl))⟩

omit [Fintype J] in
theorem Credit.skip (hi : i ∉ p.active) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (Z : Matrix (Line m) (Line m) K) (L : Matrix I (Line m) K) :
    Credit p C R Z L (pushSpace (p.group i)
      (1 : Matrix (Line (p.group i).card) (Line (p.group i).card) K)) i := by
  rw [push_id]
  exact ⟨fun h => (hi h).elim,fun _ => Rows.self _,(Rows.self _).mul L⟩

omit [Fintype J] in
theorem Passive.gone (h : Disjoint G S) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) : Passive (proj K G) C R S := by
  intro F _ f x M hx hr
  have hz : proj F G * scales x = 0 := by
    ext i j
    rw [proj_mul]
    split
    · rename_i hi
      have hh := hx _ (disjoint_left.mp h hi)
      by_cases h : i = j
      · subst j; simp [scales,hh]
      · simp [scales,h]
    · rfl
  have he := congrArg (proj F G * ·) hr.left
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.zero_mul,
    Matrix.zero_mul,zero_add] at he
  rw [proj_map,← he,Matrix.zero_mul]

omit [Fintype J] in
theorem Ledger.gone (e : Epoch m J K) (h : Disjoint G e.active) :
    Ledger e (pushSpace G (1 : Matrix (Line G.card) (Line G.card) K)) := by
  rw [push_id]
  apply Ledger.single
  refine ⟨e.base,e.base,?_,Passive.gone h _ _,fun _ _ => Passive.gone h _ _⟩
  rw [sub_self]
  exact Rows.of_entry fun _ => zero_mem _

theorem Ledger.pass {X : Matrix (Line G.card) (Line G.card) K}
    (hc : Rows (C-e.base) e.changes) (hz : ann Z = e.input)
    (hp : Passive (extendM G Xᵀ) C (supply G C e.rhs Z) G) :
    Ledger e (pushSpace G X) := by
  rw [← push_rows]
  apply Ledger.single
  exact ⟨C,blocked G C,hc,hp.base.block (proj_fixed _) _,
    fun _ h => (hp.off (hz.le.trans h)).block (proj_fixed _) _⟩

omit [Fintype J] in
theorem Chart.ann {T : Type} [Fintype T] {P : Matrix T T K}
    {D : Finset T} {V : Submodule K (T → K)} (hp : Chart P D V) :
    Large.ann Pᵀ = V := by
  rw [Large.ann,Matrix.transpose_transpose,hp.kernel]

omit [Fintype J] in
theorem Credit.whole {P : Matrix (Line m) (Line m) K} {D : Finset (Line m)}
    (hp : p.Valid a) (hc : Chart P D V) (hv : Divided p V)
    (h : ∀ i, Credit p C R Z L V i) : Rows L V := by
  rw [← hc.ann,rows_ann]
  ext i j
  have h₁ := (h j.1).left
  rw [← hc.ann,rows_ann,Matrix.mul_assoc] at h₁
  have h₂ : (proj K (p.group j.1)*Pᵀ).col j = Pᵀ.col j := by
    ext k
    change (proj K (p.group j.1)*Pᵀ) k j = Pᵀ k j
    rw [proj_mul]
    split
    · rfl
    · rename_i hk
      exact (hc.outside hv (hp.closed _) (hp.self _) hk).symm
  have hh := congrArg (fun A => A.col j) h₁
  rw [Matrix.col_mul_eq_mulVec_col,h₂,← Matrix.col_mul_eq_mulVec_col] at hh
  exact congrFun hh i

end Rank2.Large
