import FastLDMI.Blocking.Records

/-!
Proof of (B5). The recursive proof peels off the two equal-width
outer layers together. All four contacts are tested on their determinant
before removing the two layers. The odd and even centres have different
initial conditions.
-/

namespace FastLDMI.Blocking.Records
open LDMI Root Finset

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U] {R : Records U K}
  {t : ℤ} {P Q : Finset U} {e f i j x y : U}

theorem strip (h : R.Group t Q) (hi : i ∈ Q) (hj : j ∈ Q)
    (gi : R.g i = t) (gj : R.g j = t) (ij : i ≠ j)
    (ge : R.g e = R.D-t) (gf : R.g f = R.D-t) (ef : e ≠ f) (gt : R.D < 2*t)
    (others : ∀ a ∈ Q \ {i,j}, R.g a < t) :
    Reg R.A (insert e (insert f Q)) ↔
      minor R.A e f i j ≠ 0 ∧ Reg R.A (Q \ {i,j}) := by
  have sep : Disjoint ({e,f}: Finset U) {i,j} := by
    rw [disjoint_left]
    intro x hx hy
    have g1 : R.g x = R.D-t := by simp at hx; rcases hx with rfl|rfl <;> assumption
    have g2 : R.g x = t := by simp at hy; rcases hy with rfl|rfl <;> assumption
    omega
  have off (a : U) (ha : a ∈ ({e,f,i,j}: Finset U)) (b : U) (hb : b ∈ Q \ {i,j}) :
      R.A a b = 0 := by
    have lo := h.low (sdiff_subset hb)
    have up := others b hb
    apply R.zero
    simp at ha
    rcases ha with rfl|rfl|rfl|rfl <;> omega
  have eq : insert e (insert f Q) = {e,f,i,j} ∪ (Q \ {i,j}) := by ext; grind
  rw [eq,reg_blocks R.alt off,reg_four R.alt ef ij sep (R.zero (by omega)) (R.zero (by omega))]

theorem two_rows (h : R.Group t Q)
    (ge : R.g e = R.D-t) (gf : R.g f = R.D-t) (ef : e ≠ f) (gt : R.D < 2*t) :
    Reg R.A (insert e (insert f Q)) ↔
      ∃ i j, R.Gold t i j Q ∧ minor R.A e f i j ≠ 0 := by
  constructor
  · intro reg
    obtain ⟨m,c⟩ := reg.matching R.alt
    have he : e ∈ insert e (insert f Q) := by simp
    have hf : f ∈ insert e (insert f Q) := by simp
    have ex (a : U) (ha : a ∈ insert e (insert f Q)) (ga : R.g a = R.D-t) :
        m a ∈ Q ∧ R.g (m a) = t := by
      have g := R.contact (c.edge ha)
      refine ⟨?_,by omega⟩
      have z := c.mem ha
      simp at z
      rcases z with u|u|u
      · rw [u] at g; omega
      · rw [u] at g; omega
      exact u
    obtain ⟨hi,gi⟩ := ex _ he ge
    obtain ⟨hj,gj⟩ := ex _ hf gf
    have ne : m e ≠ m f := fun eq => ef ((c.inv he).symm.trans ((congrArg m eq).trans (c.inv hf)))
    have others (a) (ha : a ∈ Q \ {m e,m f}) : R.g a < t := by
      obtain ⟨haQ,ho⟩ := mem_sdiff.mp ha
      have hS : a ∈ insert e (insert f Q) := by simp [haQ]
      have gap := R.contact (c.edge hS)
      have n := c.mem hS
      simp at n
      have inv := c.inv hS
      rcases n with u|u|u
      · rw [u] at inv; exact (ho (by simp [inv])).elim
      · rw [u] at inv; exact (ho (by simp [inv])).elim
      have low := h.low u
      omega
    obtain ⟨det,prev⟩ := (strip h hi hj gi gj ne ge gf ef gt others).mp reg
    exact ⟨_,_,⟨h,hi,hj,gi,gj,ne,prev⟩,det⟩
  · rintro ⟨i,j,u,det⟩
    exact (strip h u.left u.right u.xlevel u.ylevel u.ne ge gf ef gt
      (fun _ hi => u.other hi)).mpr ⟨det,u.reg⟩

theorem Gold.even (h : R.Gold t x y P) (eq : 2*t = R.D+2) :
    Edge R.A (R.m x) (R.m y) ∧ P = R.packet x y ∅ := by
  obtain ⟨Q,u,rfl,r⟩ := h.strict (by omega)
  have z : Q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have lo := u.low hi
    have up := u.level hi
    omega
  subst Q
  exact ⟨(reg_two R.alt).mp r,rfl⟩

theorem gold_even (hx : x ∈ R.E) (hy : y ∈ R.E)
    (gx : R.g x = t) (gy : R.g y = t) (eq : 2*t = R.D+2)
    (edge : Edge R.A (R.m x) (R.m y)) : R.Gold t x y (R.packet x y ∅) := by
  have ne : x ≠ y := fun h => R.alt.ne edge (congrArg _ h)
  exact gold_strict hx hy gx gy ne (by omega) (R.empty _) ((reg_two R.alt).mpr edge)

theorem Gold.next (h : R.Gold t x y P) (gt : R.D+2 < 2*t) :
    ∃ i j Q, R.Gold (t-1) i j Q ∧ minor R.A (R.m x) (R.m y) i j ≠ 0 ∧
      P = R.packet x y Q := by
  obtain ⟨Q,u,rfl,r⟩ := h.strict (by omega)
  have gx := h.group.mate h.left h.xlevel
  have gy := h.group.mate h.right h.ylevel
  have ne : R.m x ≠ R.m y := by
    intro e
    exact h.ne ((h.group.pairs.inv h.left).symm.trans
      ((congrArg R.m e).trans (h.group.pairs.inv h.right)))
  obtain ⟨i,j,v,det⟩ := (two_rows u (show R.g (R.m x) = _ from by omega)
    (show R.g (R.m y) = _ from by omega) ne (by omega)).mp r
  exact ⟨_,_,_,v,det,rfl⟩

theorem gold_next (hx : x ∈ R.E) (hy : y ∈ R.E)
    (gx : R.g x = t) (gy : R.g y = t) (gt : R.D+2 < 2*t)
    (u : R.Gold (t-1) i j Q) (det : minor R.A (R.m x) (R.m y) i j ≠ 0) :
    R.Gold t x y (R.packet x y Q) := by
  have ne : R.m x ≠ R.m y := by intro e; rw [e] at det; exact det (cross_self _)
  have ex := R.record hx
  have ey := R.record hy
  apply gold_strict hx hy gx gy (fun e => ne (congrArg _ e)) (by omega) u.group
  exact (two_rows u.group (by omega) (by omega) ne (by omega)).mpr ⟨i,j,u,det⟩

end FastLDMI.Blocking.Records
