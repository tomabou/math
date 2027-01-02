import NR15.Root.Ranges

/-! Extensional semantics of a bounded discrepancy scan. The scan
may stop reporting after completing the prescribed number of hits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {x y z : F} {i j k v B : ℕ}
  {l a b : Stack}

def support (l : Stack) := (range l.1).image l.2

def Emits (B : ℕ) (l a : Stack) (V : Finset ℕ) :=
  ∃ U ⊆ V, support a = support l ∪ U ∧ a.1 = l.1+U.card ∧ a.1 ≤ B ∧ (a.1 < B → U = V)

theorem Emits.cap (h : Emits B l a V) : a.1 ≤ B := by
  obtain ⟨_,_,_,_,y,_⟩ := h
  exact y

theorem Emits.mono (h : Emits B l a V) : l.1 ≤ a.1 := by
  obtain ⟨_,_,_,m,_⟩ := h
  omega

theorem Emits.nothing (h : Emits B l a V) (n : l.1 < B) (v : a.1 = l.1) :
    V = ∅ := by
  obtain ⟨U,_,_,m,_,p⟩ := h
  exact (p (by omega)).symm.trans (card_eq_zero.mp (by omega))

theorem Emits.empty (h : Emits B l a V) (e : V = ∅) : a.1 = l.1 := by
  obtain ⟨U,s,_,m,_⟩ := h
  have y : U = ∅ := Subset.antisymm (s.trans e.subset) (empty_subset _)
  simpa [y] using m

theorem silent (p : l.1 ≤ B) (g : l.1 = B ∨ V = ∅) :
    Emits B l l V :=
  ⟨∅,empty_subset _,by simp,by simp,p,fun h => (g.resolve_left h.ne).symm⟩

theorem found (p : l.1 < B) (k : ℕ) : Emits B l (Stack.push l k) {k} := by
  have u : Stack.Names id l (support l) := by simp [Stack.Names,support]
  have j := u.push k
  refine ⟨{k},Subset.refl _,?_,by simp [Stack.push],p,fun _ => rfl⟩
  simpa [Stack.Names,support,union_comm] using j

theorem Emits.trans (h : Emits B l a V) (g : Emits B a b W) (d : Disjoint V W) :
    Emits B l b (V ∪ W) := by
  obtain ⟨L,s,r,t,u,q⟩ := h
  obtain ⟨R,w,z,m,k,p⟩ := g
  refine ⟨L ∪ R,union_subset_union s w,by rw [z,r,union_assoc],?_,k,?_⟩
  · rw [card_union_of_disjoint (d.mono s w)]
    omega
  intro h
  rw [p h,q (by omega)]

def delta (A : Grid F) (i j : ℕ) (x : F) (V : Finset ℕ) :=
  V.filter (fun k => A j k ≠ x * A i k)

theorem delta_empty : delta A i j x V = ∅ ↔ EqOn A V i j x := by
  simp [delta,eq_empty_iff_forall_notMem,EqOn]

theorem delta_union :
    delta A i j x (V ∪ W) = delta A i j x V ∪ delta A i j x W :=
  filter_union ..

theorem delta_disjoint (d : Disjoint V W) :
    Disjoint (delta A i j x V) (delta A i j x W) :=
  d.mono (filter_subset ..) (filter_subset ..)

theorem delta_leaf {t : ℕ} (h : V = leaf t) (m : ¬ EqOn A V i j x) :
    delta A i j x V = {t-1} := by
  have e : delta A i j x V ≠ ∅ := fun b => m (delta_empty.mp b)
  have s : delta A i j x V ⊆ {t-1} := by
    rw [h]
    refine (filter_subset ..).trans ?_
    unfold leaf
    split <;> simp
  obtain ⟨k,h₁⟩ := nonempty_iff_ne_empty.mpr e
  exact Subset.antisymm s (singleton_subset_iff.mpr ((mem_singleton.mp (s h₁)) ▸ h₁))

end NR15.Root.DNS.RangeCheck
