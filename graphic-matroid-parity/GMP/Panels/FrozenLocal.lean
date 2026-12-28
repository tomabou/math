import GMP.Panels.FrozenTight
import GMP.Panels.InnerEqual
import GMP.Panels.PfNull

/-!
# The local price bound in the recorded support
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

abbrev localPrice (i : ℕ) (Q : UMP.Selection m) :=
  InnerPrice h.prices (h.support ∅ Q) (h.members i)

abbrev paid (i : ℕ) (Q : UMP.Selection m) :=
  InnerPrice.Paid h.prices (h.support ∅ Q) (h.members i)

noncomputable def weight (i : ℕ) (Q : UMP.Selection m) := Pf.co t (h.zone i Q)

theorem tip_height (hi : h.family.keep k i) :
    h.prices.level (exposed (h.members i) (h.tip i,h.bud i)) +
      UMP.Frozen.count (h.members i) (h.support ∅ Q).real = (h.target i Q : ℤ) := by
  have eq : exposed (h.members i) (h.tip i,h.bud i) = h.tip i :=
    ite_eq_left (h.split hi.1).2.1
  rw [h.price_level,eq,h.count_real hi.1,target,Nat.cast_add]
  rfl

theorem inner (hi : h.family.keep k i) (mx : x ∈ h.zone i Q)
    (p : OnSupport t ((h.zone i Q).erase x) M) : h.localPrice i Q M x := by
  have eq := h.zone_eq (Q := Q) hi.1 (empty_subset h.roots)
  rw [eq] at mx p
  refine ⟨h.admissible (empty_subset _) Q,h.laminar,h.pos hi,mx,p.1,?_,
    fun e m => h.feasible' _ _ (p.2 e m).1⟩
  intro e m
  obtain ⟨_,a,b⟩ := p.2 _ m
  exact ⟨(mem_inter.mp (mem_of_mem_erase a)).1,(mem_inter.mp (mem_of_mem_erase b)).1⟩

theorem paid_of_term (hi : h.family.keep k i) (mx : x ∈ h.zone i Q)
    (p : OnSupport t ((h.zone i Q).erase x) M) (eq : h.level x = h.target i Q) :
    h.paid i Q M x := by
  apply (h.inner hi mx p).paid (h.split hi.1).1 (h.split_cross hi.1)
  rw [h.tip_height hi,h.price_level,eq]

theorem bound (hi : h.family.keep k i) (nz : h.weight i Q x ≠ 0) :
    h.level x ≤ h.target i Q := by
  obtain ⟨mx,M,p⟩ := Pf.exposed nz
  have bill := (h.inner hi mx p).bound (h.split hi.1).1 (h.split_cross hi.1)
  rw [h.price_level,h.tip_height hi] at bill
  exact_mod_cast bill

theorem paid_of (hi : h.family.keep k i) (nz : h.weight i Q x ≠ 0)
    (eq : h.level x = h.target i Q) : ∃ M, h.paid i Q M x := by
  obtain ⟨mx,M,p⟩ := Pf.exposed nz
  exact ⟨M,h.paid_of_term hi mx p eq⟩

theorem null (z) (m : z ∈ h.zone i Q) :
    (∑ y, GMP.Search.Physical.bit t.A z y * h.weight i Q y) = 0 :=
  Pf.null_all (history_core _ h.ok).bi m

theorem diagonal (hi : h.Outer i) (mx : x ∈ h.members i) (scan : t.Listed x) :
    h.weight i (h.active i x) x = 1 := by
  obtain ⟨_,p⟩ := h.arm hi mx scan
  exact Pf.co_one (p.included (List.mem_toFinset.mpr p.endpt)) p.covered p.unique

theorem triangle (hi : h.Outer i) (mx : x ∈ h.members i) (scan : t.Listed x)
    {y} (listed : t.Listed y) (visible : ¬t.Sealed y)
    (lt : (config G.matrix s).rank t x < (config G.matrix s).rank t y) :
    h.weight i (h.active i x) y = 0 := by
  obtain ⟨_,p⟩ := h.arm hi mx scan
  by_contra nz
  obtain ⟨my,c⟩ := Pf.exposed nz
  exact not_le.mpr lt (p.upper listed visible my c)

end GMP.Panels.FrozenChart
