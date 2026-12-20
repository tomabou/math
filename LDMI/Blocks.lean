import LDMI.Support

/-! Block separation and congruences used in reduction and repair. -/
open Finset
open scoped symmDiff
namespace LDMI

variable {K V : Type*} [Field K] [DecidableEq V] [Fintype V] {s t : Finset V}
  {A B : Mat V K} {x y : V} {v : V → K}

theorem Reg.part (h : Reg A (s ∪ t)) (off : ∀ i ∈ t, ∀ j ∈ s, A i j = 0) :
    Reg A s := by
  intro v hv
  apply h
  refine ⟨hv.1.mono subset_union_left, fun i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact hv.2 _ hi
  · exact mv_vanish hv.1 (off i hi)

theorem Null.part (h : Null A (s ∪ t) v) (off : ∀ i ∈ s, ∀ j ∈ t, A i j = 0) :
    Null A s (fun j => if j ∈ s then v j else 0) := by
  refine ⟨fun i hi => if_neg hi, fun i hi => ?_⟩
  refine Eq.trans ?_ (h.2 i (mem_union_left _ hi))
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ s
  · simp [hj]
  by_cases ht : j ∈ t
  · simp [off i hi j ht]
  · simp [hj,h.1 j (by grind)]

theorem reg_blocks (a : Alt A) (off : ∀ i ∈ s, ∀ j ∈ t, A i j = 0) :
    Reg A (s ∪ t) ↔ Reg A s ∧ Reg A t := by
  have off' : ∀ i ∈ t, ∀ j ∈ s, A i j = 0 :=
    fun i hi j hj => by rw [a.skew,off j hj i hi, neg_zero]
  constructor
  · intro h
    exact ⟨h.part off', (show Reg A (t ∪ s) by rwa [union_comm]).part off⟩
  · rintro ⟨hs,ht⟩ v hv i
    by_cases hi : i ∈ s
    · simpa [hi] using hs _ (hv.part off) i
    by_cases hj : i ∈ t
    · rw [union_comm] at hv
      simpa [hj] using ht _ (hv.part off') i
    exact hv.1 i (by grind)

/-- The cut can carry nonzero entries, provided none occur in a matching. -/
theorem reg_separated (a : Alt A) (d : Disjoint s t)
    (nocross : ∀ m, Match (Edge A) (s ∪ t) m → ∀ i ∈ s, m i ∈ s) :
    Reg A (s ∪ t) ↔ Reg A s ∧ Reg A t := by
  let B : Mat V K := fun i j => if (i ∈ s ↔ j ∈ s) then A i j else 0
  have b : Alt B := by
    constructor
    · simp [B,a.diag]
    · intro i j; have := a.skew i j; unfold B; grind
  have eq : ∀ i j, Edge B i j → Edge A i j := by
    intro i j e; unfold Edge B at *; grind
  have agree : ∀ m, Match (Edge A) (s ∪ t) m → ∀ i ∈ s ∪ t, A i (m i) = B i (m i) := by
    intro m h i hi
    have e : i ∈ s ↔ m i ∈ s :=
      ⟨nocross m h i, fun hj => h.inv hi ▸ nocross m h (m i) hj⟩
    exact (if_pos e).symm
  have h0 : Reg A (s ∪ t) ↔ Reg B (s ∪ t) := by
    constructor
    · intro h
      exact h.of_support a b fun m hm =>
        agree m (hm.mono fun i _ j _ e => e.elim id (eq i j))
    · intro h
      apply h.of_support b a
      intro m hm i hi
      exact (agree m (hm.mono fun k _ j _ e => e.elim (eq k j) id) i hi).symm
  rw [h0, reg_blocks b (s := s) (t := t) (by intro i hi j hj; unfold B; grind)]
  exact and_congr (reg_congr fun i hi j hj => if_pos (by grind : i ∈ s ↔ j ∈ s))
    (reg_congr fun i hi j hj => if_pos (by grind : i ∈ s ↔ j ∈ s))

/-- A simultaneous addition of multiples of coordinate y to other
coordinates. These are columns and the corresponding rows. -/
def shear (A : Mat V K) (y : V) (c : V → K) : Mat V K :=
  fun i j => A i j + c i * A y j + c j * A i y

omit [DecidableEq V] [Fintype V] in
@[simp] theorem shear_zero (A : Mat V K) (y : V) :
    shear A y (fun _ => 0) = A := by
  funext i j; simp [shear]

variable {c : V → K}

omit [DecidableEq V] [Fintype V] in
theorem Alt.shear (a : Alt A) (y : V) (c : V → K) : Alt (LDMI.shear A y c) where
  diag i := by unfold LDMI.shear; rw [a.diag, a.skew y i]; ring
  skew i j := by
    unfold LDMI.shear
    rw [a.skew i j, a.skew y j, a.skew i y]
    ring

omit [DecidableEq V] [Fintype V] in
theorem shear_row (a : Alt A) (hy : c y = 0) (j : V) :
    shear A y c y j = A y j := by simp [shear,hy,a.diag]

omit [DecidableEq V] [Fintype V] in
theorem shear_col (a : Alt A) (hy : c y = 0) (i : V) :
    shear A y c i y = A i y := by simp [shear,hy,a.diag]

omit [DecidableEq V] [Fintype V] in
theorem shear_add (a : Alt A) (hy : c y = 0) (d : V → K) :
    shear (shear A y c) y d = shear A y (fun i => c i + d i) := by
  funext i j
  rw [shear, shear_row a hy, shear_col a hy]
  unfold shear; ring

omit [DecidableEq V] in
theorem mv_shear (A : Mat V K) (y : V) (c v : V → K) (i : V) :
    mv (shear A y c) v i =
      mv A v i + c i * mv A v y + A i y * ∑ j, c j * v j := by
  simp only [mv, shear, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem Reg.shear_mem (h : Reg A s) (a : Alt A) (hy : y ∈ s) (hc : c y = 0) :
    Reg (shear A y c) s := by
  intro v hv
  let z := ∑ j, c j * v j
  have ey := hv.2 y hy
  rw [mv_shear, hc, a.diag] at ey
  simp only [zero_mul,add_zero] at ey
  have hn : Null A s (fun i => v i + if i = y then z else 0) := by
    refine ⟨fun i hi => by simp [hv.1 i hi, show i ≠ y by grind], fun i hi => ?_⟩
    have he := hv.2 i hi
    rw [mv_shear, ey, mul_zero, add_zero] at he
    rw [mv_bump]; exact he
  have e : z = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = y
    · subst j; simp [hc]
    · have := h _ hn j
      simp [hj] at this
      simp [this]
  intro i
  simpa [e] using h _ hn i

theorem reg_shear_mem (a : Alt A) (hy : y ∈ s) (hc : c y = 0) :
    Reg (shear A y c) s ↔ Reg A s := by
  refine ⟨fun h => ?_, fun h => h.shear_mem a hy hc⟩
  have h' := h.shear_mem (a.shear y c) hy (c := fun i => -c i) (by simp [hc])
  rw [shear_add a hc] at h'
  simpa using h'

/-- External addition in §1.2, using singularity of each replacement. -/
theorem Reg.shear_one (h : Reg A s) (a : Alt A) (hx : x ∈ s) (y : V) (d : K)
    (no : ¬Reg A (insert y (s.erase x))) :
    Reg (shear A y (fun i => if i = x then d else 0)) s := by
  obtain ⟨z,hz,e⟩ := h.hole a hx
  let c := fun i => if i = x then d else 0
  have h0 : mv A z y = 0 := not_ne_iff.mp (mt (hz.reg_insert a y).mpr no)
  have hs : Hole (shear A y c) (s.erase x) z := by
    apply hz.congr
    intro i hi j hj
    simp [shear,c,(mem_erase.mp hi).1,(mem_erase.mp hj).1]
  have ec : ∑ j, c j * z j = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases ej : j = x
    · subst j; simp [hz.null.1 x (by simp)]
    · simp [c,ej]
  have h1 : mv (shear A y c) z x ≠ 0 := by simp [mv_shear,e,h0,ec]
  have hr := (hs.reg_insert (a.shear ..) _).mpr h1
  rwa [insert_erase hx] at hr

theorem Reg.shear (h : Reg A s) (a : Alt A) (hc : c y = 0)
    (no : ∀ x ∈ s, c x ≠ 0 → ¬Reg A (insert y (s.erase x))) :
    Reg (LDMI.shear A y c) s := by
  let cut (t : Finset V) := fun i => if i ∈ t then c i else 0
  have hy (t) : cut t y = 0 := by simp [cut,hc]
  suffices hh : ∀ t ⊆ s, Reg (LDMI.shear A y (cut t)) s by
    apply (hh s (Subset.refl _)).congr
    intro i hi j hj; simp [LDMI.shear,cut,hi,hj]
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simpa [cut] using h
  | @insert x t hx ih =>
    intro ht
    have hs := ih (by grind)
    by_cases ez : c x = 0
    · have eq : cut (insert x t) = cut t := by funext i; unfold cut; grind
      rwa [eq]
    have hxs : x ∈ s := ht (mem_insert_self ..)
    have hn : ¬Reg (LDMI.shear A y (cut t)) (insert y (s.erase x)) := by
      rw [reg_shear_mem a (mem_insert_self ..) (hy t)]
      exact no x hxs ez
    have hp := hs.shear_one (a.shear ..) hxs y (c x) hn
    rw [shear_add a (hy t), show (fun i => cut t i + if i = x then c x else 0) =
          cut (insert x t) by funext i; unfold cut; grind] at hp
    exact hp

end LDMI
