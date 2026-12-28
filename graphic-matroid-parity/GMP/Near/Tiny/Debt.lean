import GMP.Near.Tiny.Local

/-!
# Potential for stale occurrences and local color mergers
-/

namespace GMP.Near.Tiny.Site

def pending (a : Site) (s : ℕ) := (Finset.range a.length).filter fun i => 0 < a.shade s i
def colors (a : Site) (s : ℕ) := (a.pending s).image (a.shade s)
def debt (a : Site) (s : ℕ) := (a.pending s).card+(a.colors s).card
def remaining (a : Site) (s x : ℕ) := a.debt s + if x = 0 then 1 else 0

variable {a : Site} {s n i j x y : ℕ}

theorem pending_iff : i ∈ a.pending s ↔ i < a.length ∧ 0 < a.shade s i := by
  simp [pending]

theorem colors_iff : x ∈ a.colors s ↔ ∃ i ∈ a.pending s, a.shade s i = x :=
  Finset.mem_image

theorem debt_le (a : Site) (s : ℕ) : a.debt s ≤ 2*a.length := by
  have hp : (a.pending s).card ≤ a.length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have hc : (a.colors s).card ≤ (a.pending s).card := Finset.card_image_le
  unfold debt
  omega

def Erased (a : Site) (s i n : ℕ) :=
  ∀ j < a.length, a.shade n j = if j = i then 0 else a.shade s j

theorem Erased.out (h : a.Erased s i n) : i ∉ a.pending n := by
  intro m
  obtain ⟨hi,pos⟩ := pending_iff.mp m
  rw [h i hi,ite_eq_left rfl] at pos
  omega

theorem Erased.kept (h : a.Erased s i n) (m : j ∈ a.pending n) :
    j ∈ a.pending s ∧ a.shade s j = a.shade n j := by
  have lt := (pending_iff.mp m).1
  have eq := h j lt
  rw [ite_eq_right (show j ≠ i from fun e => h.out (e ▸ m))] at eq
  exact ⟨pending_iff.mpr ⟨lt,(pending_iff.mp m).2.trans_eq eq⟩,eq.symm⟩

theorem Erased.less (h : a.Erased s i n) (m : i ∈ a.pending s) (x : ℕ) :
    a.remaining n x < a.remaining s x := by
  have hp : a.pending n ⊆ a.pending s := fun _ z => (h.kept z).1
  have hc : a.colors n ⊆ a.colors s := by
    intro v hv
    obtain ⟨j,q,rfl⟩ := colors_iff.mp hv
    exact colors_iff.mpr ⟨j,h.kept q⟩
  have strict := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hp).mpr ⟨_,m,h.out⟩)
  exact Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le strict (Finset.card_le_card hc)) _

end GMP.Near.Tiny.Site
