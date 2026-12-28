import GMP.Shell.Layout

/-!
# Every active shell row resolves to its reserved zero copy
-/

namespace GMP.Shell.Layout

open Meta

variable {a : Table} {m ℓ r H j : ℕ} {b : Array Meta}

def Family (a : Table) (ℓ H j : ℕ) :=
  H ≠ 0 ∧ H < a.size ∧ 0 < j ∧ j ≤ depth a ℓ H a.size ∧ odd (atName a H)

def shellKind (z : Meta) := z.kind = 3 ∨ z.kind = 4

@[simp] theorem kind_ordered (k x u y v H j g : ℕ) :
    (ordered k x u y v H j g).kind = k := by unfold ordered; split <;> rfl

@[simp] theorem kind_shell (a : Table) (m ℓ H j x k : ℕ) :
    (shellRecord a m ℓ H j x k).kind = k := by simp [shellRecord]

@[simp] theorem kind_direct (a : Table) (r : ℕ) : (direct a r).kind = 1 := by simp [direct]

theorem shell_fields (a : Table) (m ℓ H j x k : ℕ) :
    let z := shellRecord a m ℓ H j x k
    let f := height a ℓ H+j
    z.shell = H ∧ z.step = j ∧ z.zeroId = firstId (first a m H j) ∧
    z.level = min (ℓ+1-f) f ∧ z.entranceHigh = decide (f ≤ ℓ+1-f) ∧
    (if z.entranceHigh then z.hi else z.lo) = (if j = 1 then H else 0) ∧
    (if z.entranceHigh then z.lo else z.hi) = x := by
  simp only [shellRecord,ordered]
  split <;> rename_i c
  · simp [c,Meta.level,Meta.hi,Meta.lo,Meta.entranceHigh,Meta.zeroId,
      Meta.shell,Meta.step]
  simp [min_eq_left (le_of_not_ge c),c,Meta.level,Meta.hi,Meta.lo,Meta.entranceHigh,
    Meta.zeroId,Meta.shell,Meta.step]

theorem Family.reserved (h : Family a ℓ H j) (fit : Fits a m ℓ) :
    j ≤ (labels a m H).length := h.2.2.2.1.trans (fit.depth_bound h.1 le_rfl)

theorem Built.zero_of_family (bld : Built a m ℓ b) (fit : Fits a m ℓ) (h : Family a ℓ H j) :
    Meta.readAt b (first a m H j) = shellRecord a m ℓ H j 0 4 := by
  rw [bld.zero H h.2.1 j h.2.2.1 (h.reserved fit),extra,
    ite_eq_left ⟨h.1,h.2.2.2⟩]

theorem Built.classify_shell (bld : Built a m ℓ b) (fit : Fits a m ℓ) (hr : r < b.size)
    (kind : shellKind (Meta.readAt b r)) :
    ∃ H j, Family a ℓ H j ∧
      ((r < a.size ∧ owner a r = H ∧ step a ℓ r = j ∧
        Meta.readAt b r = shellRecord a m ℓ H j r 3) ∨
       (r = first a m H j ∧ Meta.readAt b r = shellRecord a m ℓ H j 0 4)) := by
  by_cases prior : r < a.size
  · rw [bld.primary _ prior] at kind ⊢
    simp only [main] at kind ⊢
    by_cases sentinel : r = 0
    · simp [sentinel,shellKind,Meta.blank,Meta.kind] at kind
    rw [ite_eq_right sentinel] at kind ⊢
    by_cases src : (atName a r).source = true
    · simp [src,shellKind,source,Meta.kind] at kind
    rw [ite_eq_right src] at kind ⊢
    by_cases no : owner a r = 0
    · rw [ite_eq_left no] at kind
      split at kind <;> simp [shellKind,show Meta.blank.kind = 0 by rfl] at kind
    rw [ite_eq_right no] at kind ⊢
    split at kind
    · next hit =>
      refine ⟨owner a r,step a ℓ r,
        ⟨no,fit.names _ prior,Nat.pos_of_ne_zero hit.2.1,step_le_depth prior hit.1,hit.2.2⟩,
        .inl ⟨prior,rfl,rfl,?_⟩⟩
      exact ite_eq_left hit
    simp [shellKind,show Meta.blank.kind = 0 by rfl] at kind
  obtain ⟨H,lim,j,pos,count,eq⟩ := bld.cover r (not_lt.mp prior) hr
  subst r
  rw [bld.zero H lim _ pos count,extra] at kind ⊢
  split at kind
  · next hit =>
    exact ⟨H,j,⟨hit.1,lim,pos,hit.2⟩,.inr ⟨rfl,ite_eq_left hit⟩⟩
  simp [shellKind,show Meta.blank.kind = 0 by rfl] at kind

theorem Built.direct_label (bld : Built a m ℓ b) (hr : r < b.size)
    (kind : (Meta.readAt b r).kind = 1) : r / 2 < m ∧ r = 2*(r/2)+1 := by
  by_cases prior : r < a.size
  · rw [bld.primary _ prior,main] at kind
    split_ifs at kind <;>
      simp only [show Meta.blank.kind = 0 by rfl,show (source r).kind = 2 by rfl,
        kind_direct,kind_shell] at kind <;> omega
  obtain ⟨H,lim,j,pos,count,eq⟩ := bld.cover r (not_lt.mp prior) hr
  rw [eq,bld.zero H lim j pos count,extra] at kind
  split at kind <;> simp [show Meta.blank.kind = 0 by rfl] at kind

end GMP.Shell.Layout
