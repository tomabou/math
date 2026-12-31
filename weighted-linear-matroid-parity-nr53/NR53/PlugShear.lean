import NR53.Stopper
import NR53.ZeroSlack

/-! Injecting an external table at distinct outward axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I V : Type} [Field F] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {A B C : Matrix I I F} {c d : I → F} {j : I} {S : Set I}

section

def plug (f : I ↪ V) (B : Matrix I I F) : Matrix V V F :=
  Matrix.of fun x y => embed f (fun i => embed f (B i) y) x

variable {f : I ↪ V}

omit [Fintype V] [DecidableEq I] in
theorem plug_at (i k : I) : plug f B (f i) (f k) = B i k := by
  rw [plug,of_apply,embed_at f.injective,embed_at f.injective]

omit [Fintype V] [DecidableEq I] in
theorem plug_left {x y : V} (q : ∀ i, x ≠ f i) : plug f B x y = 0 :=
  embed_out q _

omit [Fintype V] [DecidableEq I] in
theorem plug_right {x y : V} (q : ∀ i, y ≠ f i) : plug f B x y = 0 := by
  by_cases m : ∃ i, x = f i
  · obtain ⟨i,rfl⟩ := m
    rw [plug,of_apply,embed_at f.injective,embed_out q]
  exact plug_left (not_exists.mp m)

omit [Fintype V] [DecidableEq I] in
theorem plug_hit {x y : V} (q : plug f B x y ≠ 0) :
    ∃ i k, x = f i ∧ y = f k ∧ B i k ≠ 0 := by
  have h : ∃ i, x = f i := Classical.byContradiction fun h => q (plug_left (not_exists.mp h))
  have g : ∃ k, y = f k := Classical.byContradiction fun g => q (plug_right (not_exists.mp g))
  obtain ⟨i,rfl⟩ := h
  obtain ⟨k,rfl⟩ := g
  exact ⟨i,k,rfl,rfl,by rwa [plug_at] at q⟩

omit [DecidableEq I] in
theorem Alt.plug (b : Alt B) (f : I ↪ V) : Alt (Skew.plug f B) := by
  apply Wedge.alt_of_entries
  · intro x
    by_contra ne
    obtain ⟨i,k,rfl,e,q⟩ := plug_hit ne
    exact q (by rw [f.injective e,b.diagonal])
  · intro x y
    by_cases m : ∃ i, x = f i
    · obtain ⟨i,rfl⟩ := m
      by_cases h : ∃ k, y = f k
      · obtain ⟨k,rfl⟩ := h
        rw [plug_at,plug_at,b.entry]
      rw [plug_right (not_exists.mp h),plug_left (not_exists.mp h),neg_zero]
    rw [plug_left (not_exists.mp m),plug_right (not_exists.mp m),neg_zero]

end

/-! New outward name for one pivot. All previous coordinates
remain available for an arbitrary selection of real axes. -/
section
variable {f : I ↪ V} {M : Matrix V V F}

section

def promote (f : I ↪ V) (j : I) : I ↪ Extended V where
  toFun i := if i = j then none else oldAt (f i)
  inj' := by
    intro i k h
    dsimp only at h
    split_ifs at h <;> simp_all [oldAt]

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem promote_at (f : I ↪ V) (j : I) : promote f j j = none := ite_eq_left rfl

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem promote_ne {i : I} (u : i ≠ j) : promote f j i = oldAt (f i) := ite_eq_right u

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem promote_old {v : V} {i : I} :
    oldAt v = promote f j i ↔ i ≠ j ∧ v = f i := by
  by_cases u : i = j
  · simp [u,promote_at,oldAt]
  simp [promote_ne u,u,oldAt]

def erasePivot (j : I) (B : Matrix I I F) : Matrix I I F :=
  Matrix.of fun i k => if i = j ∨ k = j then 0 else B i k

omit [Fintype V] in
theorem plug_old (x y : V) :
    plug (promote f j) B (oldAt x) (oldAt y) = plug f (erasePivot j B) x y := by
  by_cases m : ∃ i, x = f i
  · obtain ⟨i,rfl⟩ := m
    by_cases h : ∃ k, y = f k
    · obtain ⟨k,rfl⟩ := h
      rw [plug_at,erasePivot,of_apply]
      by_cases a : i = j
      · rw [ite_eq_left (Or.inl a)]
        exact plug_left fun l e => (promote_old.mp e).1 ((f.injective (promote_old.mp e).2).symm.trans a)
      by_cases b : k = j
      · rw [ite_eq_left (Or.inr b)]
        exact plug_right fun l e => (promote_old.mp e).1 ((f.injective (promote_old.mp e).2).symm.trans b)
      rw [← promote_ne a,← promote_ne b,plug_at,ite_eq_right (not_or.mpr ⟨a,b⟩)]
    rw [plug_right (f := promote f j) (fun i e => h ⟨i,(promote_old.mp e).2⟩),
      plug_right (not_exists.mp h)]
  rw [plug_left (f := promote f j) (fun i e => m ⟨i,(promote_old.mp e).2⟩),
    plug_left (not_exists.mp m)]

omit [Fintype V] in
theorem plug_top (a : Alt B) (x : V) :
    plug (promote f j) B none (oldAt x) = embed f (B j) x := by
  by_cases m : ∃ i, x = f i
  · obtain ⟨i,rfl⟩ := m
    rw [embed_at f.injective]
    by_cases b : i = j
    · rw [b,a.diagonal]
      exact plug_right fun l e => (promote_old.mp e).1 (f.injective (promote_old.mp e).2).symm
    rw [← promote_ne b,← promote_at f j,plug_at]
  rw [plug_right (fun i e => m ⟨i,(promote_old.mp e).2⟩),embed_out (not_exists.mp m)]

end

/-! After the forced axes are eliminated, the row and column
of the pivot are added with the saved coefficients, even over
a field of characteristic two. -/
section

def singleShear (j : I) (c : I → F) (B : Matrix I I F) : Matrix I I F :=
  Matrix.of fun i k => B i k + c k * B i j + c i * B j k

def wiredPivot (j : I) (c : I → F) := axis F j + c

theorem split_single (a : Alt B) (j : I) (c : I → F) :
    singleShear j c B = erasePivot j B + biv (wiredPivot j c) (B j) := by
  ext i k
  simp only [singleShear,Matrix.add_apply,erasePivot,biv,Matrix.sub_apply,vecMulVec_apply,wiredPivot,
    Pi.add_apply,of_apply,axis]
  have d := a.diagonal j
  by_cases e : i = j
  · subst i
    by_cases g : k = j
    · simp [g,d]
    simp [g,d]
    ring
  rw [a.entry i j]
  by_cases g : k = j
  · simp [e,g,d,a.entry i j]
    ring
  simp [e,g]
  ring

omit [DecidableEq I] [Fintype V] in
theorem plug_sum (B C : Matrix I I F) (f : I ↪ V) :
    plug f (B + C) = plug f B + plug f C := by
  ext x y
  by_cases m : ∃ i, x = f i
  · obtain ⟨i,rfl⟩ := m
    by_cases g : ∃ k, y = f k
    · obtain ⟨k,rfl⟩ := g
      rw [Matrix.add_apply,plug_at,plug_at,plug_at,Matrix.add_apply]
    simp only [Matrix.add_apply,plug_right (not_exists.mp g),zero_add]
  simp only [Matrix.add_apply,plug_left (not_exists.mp m),zero_add]

omit [DecidableEq I] [Fintype V] in
theorem plug_biv (c d : I → F) (f : I ↪ V) :
    plug f (biv c d) = biv (embed f c) (embed f d) := by
  ext x y
  by_cases m : ∃ i, x = f i
  · obtain ⟨i,rfl⟩ := m
    by_cases g : ∃ k, y = f k
    · obtain ⟨k,rfl⟩ := g
      rw [plug_at]
      simp only [biv,Matrix.sub_apply,vecMulVec_apply,embed_at f.injective]
    rw [plug_right (not_exists.mp g)]
    simp [biv,vecMulVec,embed_out (not_exists.mp g)]
  rw [plug_left (not_exists.mp m)]
  simp [biv,vecMulVec,embed_out (not_exists.mp m)]

end

/-! Local physicalization with arbitrary already installed
contacts and arbitrary later external contacts. -/
section

def attach (M : Matrix V V F) (f : I ↪ V) (j : I) (c : I → F) :=
  stopper M (embed f (wiredPivot j c)) 0

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem middle_out (f : I ↪ V) (j : I) (i : I) :
    some none ≠ promote f j i := by
  by_cases a : i = j
  · rw [a,promote_at]
    simp
  rw [promote_ne a]
  simp [oldAt]

theorem attach_plug (a : Alt B) :
    attach M f j c + plug (promote f j) B =
      stopper (M + plug f (erasePivot j B)) (embed f (wiredPivot j c)) (embed f (B j)) := by
  have l := a.plug (promote f j)
  ext x y
  rw [Matrix.add_apply]
  rcases x with _|(_|x) <;> rcases y with _|(_|y)
  · rw [l.diagonal,add_zero]
    rfl
  · rw [plug_right (middle_out f j),add_zero]
    rfl
  · change (0:F) + plug (promote f j) B none (oldAt y) = _
    rw [zero_add,plug_top a]
    rfl
  · rw [plug_left (middle_out f j),add_zero]
    rfl
  · rw [plug_left (middle_out f j),add_zero]
    rfl
  · rw [plug_left (middle_out f j),add_zero]
    rfl
  · change -(0:F) + plug (promote f j) B (oldAt x) none = _
    rw [neg_zero,zero_add,l.entry,plug_top a]
    rfl
  · rw [plug_right (middle_out f j),add_zero]
    rfl
  · change M x y + plug (promote f j) B (oldAt x) (oldAt y) = _
    rw [plug_old]
    rfl

theorem attach_iff (a : Alt B) (T : Set V) :
    NonsingularOn (attach M f j c + plug (promote f j) B) (requireBoth T) ↔
      NonsingularOn (M + plug f (singleShear j c B)) T := by
  rw [attach_plug a,stopper_iff,split_single a,plug_sum,plug_biv,add_assoc]

end

end

end NR53.Skew
