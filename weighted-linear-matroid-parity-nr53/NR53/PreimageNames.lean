import NR53.Preimages

/-! Recover the typed enumeration realized by a bucket of scalar IDs. -/
set_option autoImplicit false
noncomputable section
namespace NR53

variable {F X : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

variable {Y : Type} {b : Ids} {v : Y → ℕ} {f : ℕ → ℕ} {n j : ℕ}

def Names (b : Ids) (v : Y → ℕ) :=
  ∃ e : Fin b.1 ≃ Y, ∀ i, v (e i) = b.2 i.val

theorem Names.count [Fintype Y] (t : Names b v) :
    b.1 = Fintype.card Y := by
  obtain ⟨e,_⟩ := t
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr e)

theorem Names.get (t : Names b v) (i : ℕ) (lt : i < b.1) :
    ∃ y, v y = b.2 i := by
  obtain ⟨e,m⟩ := t
  exact ⟨e ⟨i,lt⟩,m _⟩

theorem Names.member (t : Names b v) (y : Y) :
    ∃ i < b.1, b.2 i = v y := by
  obtain ⟨e,m⟩ := t
  exact ⟨_,(e.symm y).isLt,by simpa using (m (e.symm y)).symm⟩

theorem named_preimages (p : Function.Injective v) (l : ∀ y, v y < n)
    (ok : ∀ i < n, f i = j ↔ ∃ y, v y = i) :
    Names (preimages f n j) v := by
  let b := preimages f n j
  have s := preimages_spec f n j
  have u (i : Fin b.1) : ∃ y, v y = b.2 i.val :=
    (ok _ (s.valid _ i.isLt).1).mp (of_decide_eq_true (s.valid _ i.isLt).2)
  choose e a using u
  have inj : Function.Injective e := fun i k h =>
    Fin.ext (s.inject _ i.isLt _ k.isLt (by rw [← a,← a,h]))
  have onto : Function.Surjective e := by
    intro y
    obtain ⟨i,h,z⟩ := s.all _ (l y) (decide_eq_true ((ok _ (l y)).mpr ⟨y,rfl⟩))
    exact ⟨⟨i,h⟩,p ((a ⟨i,h⟩).trans z)⟩
  exact ⟨Equiv.ofBijective e ⟨inj,onto⟩,a⟩

end NR53
