import NR15.Tier.YaMerge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Filtered Classical

variable {T : Type*} [Monoid T]
  {f g h : ℕ → T} {P Q R : ℕ → Prop} {a b : ℕ → ℕ} {l m n : ℕ}

structure Strand (f h : ℕ → T) (P R : ℕ → Prop) (a : ℕ → ℕ) (m n : ℕ) : Prop where
  range : ∀ i < m, a i < n
  inject : ∀ i < m, ∀ j < m, a i = a j → i = j
  valid : ∀ i < m, P i ↔ R (a i)
  fact : ∀ i < m, P i → f i = h (a i)
  exchange : ∀ i < m, P i → ∀ j < m, P j → i < j → a j < a i → Commute (h (a j)) (h (a i))

def spanAt (a : ℕ → ℕ) (P : ℕ → Prop) (m i : ℕ) :=
  ∃ j < m, P j ∧ i = a j

theorem Strand.equiv (u : Strand f h P R a m n) :
    chain f P m = chain h (spanAt a P m) n := by
  apply reorder (R:=fun i j => i < m ∧ P i ∧ j = a i)
  · intro i x y
    exact ⟨_,u.range _ x,⟨_,x,y,rfl⟩,x,y,rfl⟩
  · rintro _ _ ⟨i,x,y,rfl⟩
    exact ⟨_,x,y,x,y,rfl⟩
  · rintro i _ ⟨x,y,rfl⟩
    exact u.fact _ x y
  · rintro _ _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
    rfl
  · rintro _ _ _ ⟨p,_,rfl⟩ ⟨q,_,e⟩
    exact u.inject _ p _ q e
  rintro i _ j _ ⟨x,y,rfl⟩ ⟨p,q,rfl⟩
  exact u.exchange _ p q _ x y

theorem interleave (u : Strand f h P R a l n) (v : Strand g h Q R b m n)
    (disjoint : ∀ i < l, ∀ j < m, a i ≠ b j)
    (covers : ∀ k < n, (∃ i < l, k = a i) ∨ (∃ j < m, k = b j))
    (swap : ∀ i < l, P i → ∀ j < m, Q j → Commute (h (a i)) (h (b j))) :
    chain h R n = chain f P l * chain g Q m := by
  rw [u.equiv,v.equiv]
  have either (k) (p : k < n) (r : R k) (q : ¬spanAt b Q m k) : spanAt a P l k := by
    rcases covers k p with ⟨i,x,rfl⟩|⟨j,y,rfl⟩
    · exact ⟨_,x,(u.valid _ x).mpr r,rfl⟩
    exact (q ⟨_,y,(v.valid _ y).mpr r,rfl⟩).elim
  refine (partition h R (spanAt b Q m) ?_ ?_).trans
    (congrArg (· * chain h (spanAt b Q m) n) (same ?_))
  · rintro k p r q _ _ ⟨j,y,z,rfl⟩
    obtain ⟨i,w,d,rfl⟩ := either k p r q
    exact swap _ w d _ y z
  · rintro _ _ ⟨_,w,d,rfl⟩
    exact (v.valid _ w).mp d
  intro k p
  constructor
  · exact fun h => either _ p h.1 h.2
  rintro ⟨i,w,d,rfl⟩
  exact ⟨(u.valid _ w).mp d,fun ⟨_,q,_,e⟩ => disjoint _ w _ q e⟩

end NR15.Root.Migrate
