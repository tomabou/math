import GMP.Panels.Virtual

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

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

theorem scan_at {r : ℕ} (hr : r < a.positions.size)
    (scan : (GMP.Shell.Layout.atName a.positions r).scanned = true)
    (own : GMP.Shell.Layout.owner a.positions r = h.topID J) :
    ∃ x, h.scanned J (GMP.Shell.Layout.step a.positions (2*k+1) r) x ∧ r = num x := by
  obtain ⟨i,x,hi,mx,rfl,eq,list⟩ := h.owner_scan r hr scan
    (own ▸ (h.id_pos J).ne')
  have e : i = J.val := h.same_top hi (h.peak J) (Names.injective (eq.symm.trans own))
  subst i
  refine ⟨x,⟨mx,list,?_⟩,rfl⟩
  rw [h.step_eq hi mx,h.active_size hi mx,Nat.add_sub_of_le (h.range hi.1.1 mx).2.1]

theorem member_bound (hi : h.Outer i) (mx : x ∈ h.members i) : h.level x ≤ 2*k+1 := by
  have r := (h.range hi.1.1 mx).2.2
  rw [(h.frame.date.records i hi.1.1).1] at r
  have := h.past _ (h.frame.date.member hi.1.1)
  omega

theorem depth_cap (J : h.Peak) : h.base J.val + h.depth J ≤ 2*k+1 := by
  suffices ∀ i ≤ a.positions.size, h.base J.val +
      GMP.Shell.Layout.depth a.positions (2*k+1) (h.topID J) i ≤ 2*k+1 from
    this _ le_rfl
  intro i
  induction i with
  | zero => intro; rw [GMP.Shell.Layout.depth]; have := h.start_le (h.peak J); omega
  | succ i ih =>
    intro hi
    have old := ih (by omega)
    rw [GMP.Shell.Layout.depth]
    split
    · next hit =>
      obtain ⟨x,e,_⟩ := h.scan_at hi hit.2 hit.1
      have u := h.member_bound (h.peak J) e.1
      rw [e.2.2] at u
      omega
    exact old

theorem direct_end (p : h.Loose) :
    h.birth (.inr p) + 1 = h.level (.inl (p.val,true)) := by
  change 2*k+1-h.level (.inl (p.val,false))+1 = _
  have := h.direct_total p
  have := h.real_positive p.val true
  omega

theorem extent {j : ℕ} (a : h.present g j) :
    0 < h.birth g + j ∧ h.birth g + j ≤ 2*k+1 := by
  obtain ⟨_,pos,up⟩ := a
  refine ⟨by omega,?_⟩
  cases g with
  | inl J =>
    rw [h.peak_birth]
    exact (Nat.add_le_add_left up _).trans (h.depth_cap J)
  | inr p =>
    obtain rfl : j = 1 := le_antisymm up pos
    rw [h.direct_end]
    have := h.direct_total p
    have := h.real_positive p.val false
    omega

theorem external {p : Fin m} (b : Bool) :
    h.owner (.inl (p,b)) = 0 ↔ p ∈ h.loose := by
  rw [h.loose_iff]
  constructor
  · rintro eq ⟨i,hi,mem⟩
    exact (positive _).ne' (((h.owner_pair hi _ b).mpr mem).symm.trans eq)
  intro out
  by_contra ne
  obtain ⟨i,keep,outer,mx,_⟩ := h.shell _ ne
  have hi : h.Outer i := ⟨keep,outer⟩
  exact out ⟨i,hi,(h.mem_pair hi p b).mpr (mx.resolve_right (h.vertex_not_bud hi _ _))⟩

theorem source_iff (x : Node n m) :
    (Frozen.atName a.positions x).source = true ↔
    ∃ z : h.roots, x = unitRow m (2*m+n) z.val := by
  rw [h.positions.source]
  simp [config,setup,roots,unitRow,Subtype.exists,eq_comm]

theorem scan_retired (e : h.scanned J j x) :
    (Frozen.atName a.positions x).source = false := by
  rw [Bool.eq_false_iff,Ne,h.source_iff]
  rintro ⟨z,rfl⟩
  exact h.outside_source (h.peak J) _ e.1

end GMP.Panels.FrozenChart
