import Rank2.History.Write

/-! A fresh key costs no potential and starts pending. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}

def birth (a : Shelf m k) (i : ℕ) (S : Area m) : Owner m :=
  ⟨(a.item i).level+1,i,S,0⟩

def extend (a : Shelf m k) (i : ℕ) (S : Area m) : Shelf m k :=
  ⟨a.size+1,Function.update a.item a.size (a.birth i S),a.cell⟩

theorem former (hj : j < a.size) : (a.extend i S).item j = a.item j :=
  Function.update_of_ne hj.ne _ _

theorem born (a : Shelf m k) (i : ℕ) (S : Area m) :
    (a.extend i S).item a.size = a.birth i S := Function.update_self ..

theorem former_status (hj : j < a.size) : (a.extend i S).active j ↔ a.active j := by
  rw [active,active,former hj]

theorem Valid.grow (a : Shelf m k) (i : ℕ) (S : Area m) : a.Grows (a.extend i S) := by
  refine ⟨Nat.le_succ _,?_,?_,?_⟩
  · intro j hj; rw [former hj]
  · intro j hj; rw [former hj]
  · intro j hj; rw [room,room,former hj]; exact Finset.Subset.refl _

theorem Valid.extend (ha : a.Valid) (hi : i < a.size) (hc : a.active i)
    (hs : S.card ≤ strip k) : (a.extend i S).Valid := by
  have hz : ¬ (a.extend i S).active a.size := by
    rw [active,born]; exact ha.positive.ne
  refine ⟨ha.positive,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with he|rfl
    · rw [former he]; exact ha.visits _ he
    · rw [born]; exact Nat.zero_le _
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with he|rfl
    · rw [former he]; exact Nat.lt_succ_of_lt (ha.base _ he)
    · rw [born]; exact Nat.lt_succ_of_lt hi
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with he|rfl
    · rw [former he,former_status (ha.base _ he)]
      exact ha.known _ he
    · rw [born]; exact (former_status hi).mpr hc
  · intro j hj hx
    have he := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun eq => hz (eq ▸ hx))
    rw [former he]; exact ha.direct _ he ((former_status he).mp hx)
  · intro j hj hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with he|rfl
    · rw [former he,former (ha.base _ he)]
      exact ha.upper _ he (mt (former_status he).mpr hx)
    · rw [born]
      change _ = ((a.extend i S).item i).level + 1
      rw [former hi]; rfl
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with he|rfl
    · rw [former he]; exact ha.length _ he
    · rw [born]; exact hs
  · intro j hj hx
    have he := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun eq => hz (eq ▸ hx))
    rw [former he]
    exact ha.bound _ he ((former_status he).mp hx)

theorem Valid.extended (ha : a.Valid) (i : ℕ) (S : Area m) :
    (a.extend i S).reserve = a.reserve := by
  have hz : ¬ (a.extend i S).active a.size := by rw [active,born]; exact ha.positive.ne
  have hw : (a.extend i S).weight a.size = 0 := by
    rw [weight,ite_eq_right hz,born,birth,zero_mul]
  change ∑ j ∈ Finset.range (a.size+1), (a.extend i S).weight j = _
  rw [Finset.sum_range_succ,hw,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [weight,former_status (Finset.mem_range.mp hj),former (Finset.mem_range.mp hj)]
  rfl
end Shelf
end Rank2.Local.History
