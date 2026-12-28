import GMP.Time.Search.OrbitBuild

/-!
# Stable slot numbers and the analysis order of leaves
-/

namespace GMP.Search.Orbit

open Mini

def serial (n : ℕ) (v : Names) (i : ℕ) :=
  if i < n then 2*(v i*n+i) else 2*i+1

variable {n i j : ℕ} {v : Names}

theorem serial_lt (hi : i < n) (hj : j < n) (h : v i < v j) :
    serial n v i < serial n v j := by
  have q := Nat.mul_le_mul_right n (show v i + 1 ≤ v j from h)
  rw [Nat.succ_mul] at q
  simp only [serial,ite_eq_left hi,ite_eq_left hj]
  omega

theorem serial_inj (n : ℕ) (v : Names) : Function.Injective (serial n v) := by
  intro i j eq
  by_cases hi : i < n <;> by_cases hj : j < n
  · rcases lt_trichotomy (v i) (v j) with a|a|a
    · exact ((serial_lt hi hj a).ne eq).elim
    · simp only [serial,ite_eq_left hi,ite_eq_left hj,a] at eq
      omega
    exact ((serial_lt hj hi a).ne eq.symm).elim
  all_goals simp only [serial,hi,hj,ite_true,ite_false] at eq; omega

structure Table (p : Line) (k : ℕ) where
  edge : Rel
  value : Names
  size : ∀ {i j}, edge i j → i < k ∧ j < k
  high : ∀ {i j x y}, edge i j → edge x y → value i = value x → i = x
  low : ∀ {i j x y}, edge i j → edge x y → value j = value y → j = y
  order : ∀ {i j x y}, edge i j → edge x y → p.born j < p.born y → value j < value y

structure Layout (p : Line) (k : ℕ) (T : MergeTree) (f : Names) : Prop where
  valid : T.Valid
  size : T.count = k
  label : Label p (Finset.range k) T 0 f

variable {p : Line} {k : ℕ} {T : MergeTree} {f : Names}

theorem layout (p : Line) (hk : 0 < k) : ∃ T f, Layout p k T f := by
  obtain ⟨T,b⟩ := p.build (Finset.range k) (Finset.nonempty_range_iff.mpr hk.ne')
  obtain ⟨f,h⟩ := b.labels 0
  exact ⟨T,f,b.valid,b.size.trans (Finset.card_range _),h⟩

namespace Layout

theorem inj (l : Layout p k T f) (hi : i < T.count) (hj : j < T.count) (eq : f i = f j) : i = j :=
  l.label.list.inj (by unfold span; omega) (by unfold span; omega) eq

theorem onto (l : Layout p k T f) (hi : i < k) : ∃ u < T.count, f u = i := by
  obtain ⟨u,h,d⟩ := l.label.list.onto _ (Finset.mem_range.mpr hi)
  exact ⟨u,by unfold span at h; omega,d⟩

variable (l : Layout p k T f) (b : Table p k)

def graph : LocalGraph T where
  valid := l.valid
  edge i j := i < T.count ∧ j < T.count ∧ b.edge (f i) (f j)
  birth i := p.born (f i)
  highKey := serial T.count (b.value ∘ f)
  lowKey := serial T.count (b.value ∘ f)
  highInj := serial_inj ..
  lowInj := serial_inj ..
  ordered := by
    intro i j x y e d t
    exact serial_lt e.2.1 d.2.1 (b.order e.2.2 d.2.2 t)
  live := fun h g => l.label.born _ h _ g

theorem bounded : (l.graph b).Bounded :=
  fun _ _ h => ⟨h.1,h.2.1⟩

end Layout

end GMP.Search.Orbit

