import FastLDMI.Blocking.DescentRun

/-!
At grade t, the row of the transfer matrix indexed by i is the
original row at its mate, or zero. Column indices are obtained
by applying the involution to the symmetric row support.
-/

namespace FastLDMI.Blocking.Layers
open LDMI Forest

variable {K : Type} [Field K] {n : ℕ} {R : Records (Fin n) K} {T : Cols n}
    {P : Steps (Fin n)} {o : Fin n} {h : ℕ} {t : ℤ}

def sides (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ) (s : ℤ) (i : Fin n) :=
  if g (m i) = s then T (m i) else ((0,[]) : Bag (Fin n))

def pack {U : Type} (L : List U) : Bag U := (L.length,L)

def panel (T : Cols n) (m : Fin n → Fin n) (g : Fin n → ℤ) (a : Fin n → Bool)
    (t : ℤ) (x : Fin n) :=
  if g x = t then pack (((T x).2.map m).filter a) else pack []

theorem field_row (R : Records (Fin n) K) (t : ℤ) (i : Fin n) :
    field R t i = if R.g (R.m i) = R.D-t then R.A (R.m i) else 0 := by
  funext x
  unfold field layer
  split_ifs <;> first | rfl | exact (R.zero (by omega)) | exact (R.zero (by omega)).symm

theorem side_support (u : Listed R.A T) (t : ℤ) :
    Listed (field R t) (sides T R.m R.g (R.D-t)) where
  length i := by unfold sides; split; exact u.length _; rfl
  unique i := by unfold sides; split; exact u.unique _; simp
  mem x i := by
    rw [field_row]
    by_cases k : R.g (R.m i) = R.D-t
    · simp [k,sides,u.mem]
    simp [k,sides]

theorem side_mass (a : Plane R o h) (T : Cols n) (t : ℤ) :
    mass (sides T R.m R.g (R.D-t)) = countAt T (reflected R) t := by
  rw [← countAt_mate a]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sides,Function.comp_apply,reflected]
  split_ifs <;> first | rfl | omega

theorem panel_index (a : Plane R o h) (u : Listed R.A T) (s : Fin n → Bool) (t : ℤ) :
    Indexed (fun i => s i) (field R t) (panel T R.m R.g s t) where
  length x := by unfold panel; split <;> rfl
  unique x := by
    unfold panel
    split
    · exact List.Nodup.filter _ (List.Nodup.map (Function.Involutive.injective a.invol) (u.unique x))
    exact .nil
  mem i x := by
    by_cases k : R.g x = t
    · simp only [panel,field,layer,k,if_true,pack,List.mem_filter,List.mem_map]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,w⟩
        exact ⟨w,by rw [a.invol]; exact (incident u _ _).mp hj⟩
      rintro ⟨v,w⟩
      exact ⟨⟨_,(incident u _ _).mpr w,a.invol _⟩,v⟩
    simp [panel,pack,field,layer,k]

theorem panel_mass (u : Listed R.A T) (s : Fin n → Bool) (t : ℤ) :
    mass (panel T R.m R.g s t) ≤ countAt T R.g t := by
  apply Finset.sum_le_sum
  intro i _
  unfold panel
  split
  · simp only [pack,u.length]
    exact (List.length_filter_le ..).trans (List.length_map _).le
  exact le_rfl

end FastLDMI.Blocking.Layers
