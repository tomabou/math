import GMP.Panels.PortSides

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

def birth (u : h.Group) := 2*k+1 - h.level (h.first u)

def tipColor (u : h.Group) := 1 - h.side (h.first u)

def ports : Layout.Ports h.Group (Node n m) Bit n (2*k+1) where
  start := h.birth
  tip := h.tipColor
  bud := fun u => atom (h.first u)
  src := fun z => atom (unitRow m (2*m+n) z)
  side := h.side
  level := h.level

theorem real_positive (p : Fin m) (b : Bool) : 0 < h.level (.inl (p,b)) := by
  have e : 0 < h.prices.level (.inl (p,b)) := (h.good _).2 rfl
  rw [h.price_level] at e
  exact_mod_cast e

theorem direct_total (p : h.Loose) :
    h.level (.inl (p.val,false)) + h.level (.inl (p.val,true)) = 2*k+2 := by
  have u := (h.admissible (empty_subset _) univ).real_levels
    (h.pairName p.val) (mem_image_of_mem _ (mem_univ p.val))
  have eq : h.prices.deadline (.inl (p.val,false)) (.inl (p.val,true)) = 2*(k:ℤ)+1 :=
    h.separate_deadline fun _ hi m => (h.outside_pair p hi false m).elim
  rw [Chart.slack,h.price_level,h.price_level,pairName] at u
  dsimp only at u
  rw [eq] at u
  omega

theorem source_level {z : Fin n} (m : z ∈ h.roots) : h.level (unitRow _ _ z) = 0 := by
  have eq := (h.admissible Subset.rfl ∅).source _ (mem_image_of_mem _ m)
  rw [h.price_level] at eq
  omega

theorem first_range (u : h.Group) : 0 < h.level (h.first u) ∧ h.level (h.first u) ≤ 2*k+1 := by
  cases u with
  | inl J =>
    change 0 < h.level (h.bud _) ∧ h.level (h.bud _) ≤ _
    rw [h.bud_level (h.peak J)]
    have := h.start_le (h.peak J)
    omega
  | inr p =>
    change 0 < h.level (.inl (p.val,false)) ∧ h.level (.inl (p.val,false)) ≤ _
    exact ⟨h.real_positive _ _,by have := h.direct_total p; have := h.real_positive p.val true; omega⟩

theorem peak_birth (J : h.Peak) : h.birth (.inl J) = h.base J.val := by
  rw [birth,first,h.bud_level (h.peak J)]
  have := h.start_le (h.peak J)
  omega

theorem peak_color (J : h.Peak) : h.tipColor (.inl J) = h.side (h.tip J.val) := by
  have eq := h.side_ne (h.walls.own _ (h.split (h.peak J).1.1).1)
  rw [tipColor,first]
  dsimp only at eq
  omega

theorem peak_side (J : h.Peak) (busy : 0 < h.lengths Q (.inl J))
    (nz : h.projected J.val Q x ≠ 0) :
    h.side x = if (h.lengths Q (.inl J)-1)%2 = h.tipColor (.inl J) then 1 else 0 := by
  obtain ⟨_,mx,w⟩ := h.projection nz
  obtain ⟨M,on⟩ := (Pf.exposed w).2
  obtain ⟨l,b⟩ := h.imbalance (h.peak J).1 mx on
  rw [h.parity_eq,h.parity_eq] at b
  rw [h.peak_length] at busy ⊢
  rw [h.peak_color]
  have := h.side_le x
  have := h.side_le (h.tip J.val)
  split <;> omega

end GMP.Panels.FrozenChart
