import GMP.Panels.PfJoin

/-!
# Marking one edge in a matching sum
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

theorem pair (a : t.A e.1 e.2 ≠ 0) (ne : e.1 ≠ e.2) :
    OnSupport t {e.1,e.2} {e} := by
  constructor
  · intro z
    by_cases l : z = e.1
    · simp [degree,hit,l,ne]
    · simp [degree,hit,l]
  · simp [a]

theorem add (h : OnSupport t ((U.erase e.1).erase e.2) M)
    (a : t.A e.1 e.2 ≠ 0) (ne : e.1 ≠ e.2) (l : e.1 ∈ U) (r : e.2 ∈ U) :
    OnSupport t U (insert e M) := by
  have d : Disjoint {e.1,e.2} ((U.erase e.1).erase e.2) := by simp
  have eq : ({e.1,e.2} : Finset V) ∪ ((U.erase e.1).erase e.2) = U := by
    rw [insert_union,singleton_union,insert_erase (mem_erase.mpr ⟨ne.symm,r⟩),insert_erase l]
  have on := join d (pair a ne) h
  rwa [eq,singleton_union] at on

theorem remove (h : OnSupport t U M) (m : e ∈ M) :
    OnSupport t ((U.erase e.1).erase e.2) (M.erase e) := by
  let W := (U.erase e.1).erase e.2
  have mem (f) (mf : f ∈ M) : f.1 ∈ W ↔ f ≠ e := by
    constructor
    · rintro mw rfl
      simp [W] at mw
    · intro n
      have a := h.exclusive m mf n (.inr rfl)
      have b := h.exclusive m mf n (.inl rfl)
      exact mem_erase.mpr ⟨a.1.symm,mem_erase.mpr ⟨b.1.symm,(h.2 f mf).2.1⟩⟩
  have same (f) (mf : f ∈ M) : f.1 ∈ W ↔ f.2 ∈ W := by
    rw [mem f mf]
    constructor
    · intro n
      have a := h.exclusive m mf n (.inr rfl)
      have b := h.exclusive m mf n (.inl rfl)
      exact mem_erase.mpr ⟨a.2.symm,mem_erase.mpr ⟨b.2.symm,(h.2 f mf).2.2⟩⟩
    · rintro mw rfl
      simp [W] at mw
  have eq : M.erase e = M.filter (fun f => f.1 ∈ W) := by
    ext f
    rw [mem_erase,mem_filter,and_comm]
    exact and_congr_right (fun m => (mem f m).symm)
  rw [eq]
  exact h.restrict ((erase_subset _ _).trans (erase_subset _ _)) same

variable [Fintype V]

noncomputable def through (t : State V Bit) (U : Finset V) (e : V × V) : Bit :=
  ((terms t U).filter (fun M => e ∈ M)).card

theorem edge (a : t.A e.1 e.2 ≠ 0) (ne : e.1 ≠ e.2) (l : e.1 ∈ U) (r : e.2 ∈ U) :
    through t U e = value t ((U.erase e.1).erase e.2) := by
  unfold through value
  congr 1
  refine card_bij' (fun M _ => M.erase e) (fun N _ => insert e N) ?_ ?_ ?_ ?_
  · intro M p
    obtain ⟨m,d⟩ := mem_filter.mp p
    exact mem_terms.mpr (remove (mem_terms.mp m) d)
  · intro N n
    exact mem_filter.mpr ⟨mem_terms.mpr (add (mem_terms.mp n) a ne l r),mem_insert_self _ _⟩
  · exact fun _ m => insert_erase (mem_filter.mp m).2
  · intro N n
    apply erase_insert
    exact fun m => notMem_erase _ _ ((mem_terms.mp n).2 e m).2.2

theorem no_edge (a : t.A e.1 e.2 = 0) : through t U e = 0 := by
  have eq : (terms t U).filter (fun M => e ∈ M) = ∅ :=
    filter_eq_empty_iff.mpr (fun M m g => ((mem_terms.mp m).2 e g).1 a)
  simp [through,eq]

end GMP.Panels.Pf
