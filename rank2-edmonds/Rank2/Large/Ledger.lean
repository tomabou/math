import Rank2.Large.MaskTest

/-! A finite history of passed local annihilator rows. The invariant
is closed under adding rows and under a change of time. At the end
the simultaneous specialization argument is applied to the entire
history at once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer Pencil

structure Epoch (m : ℕ) (J K : Type) [Field K] where
  base : Matrix (Line m) (Line m) K
  changes : Submodule K (Line m → K)
  active : Finset (Fin m)
  rhs : Matrix (Line m) J K
  input : Submodule K (Line m → K)

variable {m : ℕ} {K I J W : Type} [Field K] [Fintype J]
  {e f : Epoch m J K} {V U : Submodule K (Line m → K)}
  {Q Z C : Matrix (Line m) (Line m) K}

structure Epoch.Continues (e f : Epoch m J K) : Prop where
  same : e.base = f.base
  rows : e.changes ≤ f.changes
  down : f.active ⊆ e.active
  right : f.rhs.mulVecLin.range ≤ e.rhs.mulVecLin.range
  tests : e.input ≤ f.input

def AllowedRow (e : Epoch m J K) (Q : Matrix (Line m) (Line m) K) :=
  ∃ C M, Rows (C-e.base) e.changes ∧
    Passive Q M e.rhs e.active ∧
    ∀ Z : Matrix (Line m) (Line m) K, e.input ≤ ann Z →
      Passive Q M ((C-M)*Z) e.active

def Ledger (e : Epoch m J K) (V : Submodule K (Line m → K)) :=
  ∃ (A : Type) (_ : Fintype A) (Q : A → Matrix (Line m) (Line m) K),
    (pile Q)ᵀ.mulVecLin.range = V ∧ ∀ i, AllowedRow e (Q i)

theorem AllowedRow.later (h : AllowedRow e Q) (hf : e.Continues f) :
    AllowedRow f Q := by
  obtain ⟨C,M,hc,hr,hz⟩ := h
  obtain ⟨D,hD⟩ := range_factor hf.right
  refine ⟨C,M,?_,?_,fun Z hZ => (hz Z (hf.tests.trans hZ)).mono hf.down⟩
  · rw [← hf.same]; exact hc.mono hf.rows
  · rw [hD]; exact (hr.right D).mono hf.down

theorem Ledger.later (h : Ledger e V) (hf : e.Continues f) : Ledger f V := by
  obtain ⟨A,hA,Q,hQ,h⟩ := h
  exact ⟨A,hA,Q,hQ,fun i => (h i).later hf⟩

omit [Fintype J] in
theorem Ledger.single (h : AllowedRow e Q) : Ledger e Qᵀ.mulVecLin.range := by
  refine ⟨Unit,inferInstance,fun _ => Q,?_,fun _ => h⟩
  exact le_antisymm (Rows.of_entry (fun i => (Rows.self Q).entry i.2))
    (Rows.of_entry fun i => (Rows.self (pile fun _ : Unit => Q)).entry ((),i))

omit [Fintype J] in
theorem Ledger.empty (e : Epoch m J K) :
    Ledger e (⊥ : Submodule K (Line m → K)) := by
  have h : AllowedRow e 0 := by
    refine ⟨e.base,e.base,?_,?_,?_⟩
    · rw [sub_self]
      exact Rows.of_entry fun _ => zero_mem _
    · intro F _ f x M _ _
      rw [Matrix.map_zero _ (map_zero f),Matrix.zero_mul,Matrix.zero_mul]
    · intro Z _ F _ f x M _ _
      rw [Matrix.map_zero _ (map_zero f),Matrix.zero_mul,Matrix.zero_mul]
  simpa only [Matrix.transpose_zero,mulVecLin_zero,LinearMap.range_zero] using Ledger.single h

omit [Fintype J] in
theorem Ledger.add (h : Ledger e V) (h' : Ledger e U) : Ledger e (V ⊔ U) := by
  obtain ⟨A,hA,Q,rfl,hQ⟩ := h
  obtain ⟨B,hB,P,rfl,hP⟩ := h'
  let R : A ⊕ B → Matrix (Line m) (Line m) K := Sum.elim Q P
  refine ⟨A ⊕ B,inferInstance,R,?_,?_⟩
  · refine le_antisymm (Rows.of_entry ?_) (sup_le (Rows.of_entry ?_) (Rows.of_entry ?_))
    · rintro ⟨i|i,j⟩
      · exact mem_sup_left ((Rows.self (pile Q)).entry (i,j))
      · exact mem_sup_right ((Rows.self (pile P)).entry (i,j))
    · exact fun i => (Rows.self (pile R)).entry (.inl i.1,i.2)
    · exact fun i => (Rows.self (pile R)).entry (.inr i.1,i.2)
  · rintro (i|i)
    · exact hQ i
    · exact hP i

theorem Ledger.estimate [Fintype W] [Fintype I] (h : Ledger e V)
    (hv : V ≤ e.input) (hz : e.input ≤ ann Z) (hc : Rows (C-e.base) e.changes)
    {D : Matrix W (Line m) K} (hd : e.changes ≤ Dᵀ.mulVecLin.range)
    (L : Matrix I (Line m) K) :
    let f := liftHom m K
    let X := displacement (boolSet e.active) (0 : Fin m → K)
    finrank K V + Z.rank + (L.map f * res (C.map f) X * e.rhs.map f).rank ≤
      m*2 + D.rank + (L*Z).rank := by
  obtain ⟨A,hA,Q,hQ,h⟩ := h
  choose B M hB hR hZ using h
  have hf (i : A) := ((hc.sub (hB i)).mono hd)
  have hf' (i : A) : Rows (C-B i) Dᵀ.mulVecLin.range := by
    simpa using hf i
  choose P hP using fun i => (hf' i).factor
  have hzero (i : A) : Q i * Z = 0 := by
    have hr : Rows (Q i) V := by
      rw [← hQ]
      exact Rows.of_entry fun j => (Rows.self (pile Q)).entry (i,j)
    exact (rows_ann _ _).mp (hr.mono (hv.trans hz))
  have hrank : finrank K V = (pile Q).rank := by
    rw [← hQ,← Matrix.rank_transpose]
    rfl
  rw [hrank]
  refine reach_specialized (M := M) _ _ hzero hP (fun i => (hR i).vanish) ?_
  intro i
  have hh := (hZ i Z hz).vanish
  dsimp only at hh
  rw [Matrix.map_mul,Matrix.map_sub _ (map_sub _),← Matrix.mul_assoc] at hh
  exact hh

end Rank2.Large
