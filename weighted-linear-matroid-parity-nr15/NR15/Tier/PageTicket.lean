import NR15.Tier.Paper
/-! Each compact list contains exactly the new ticket. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 Sum Finset Sparse SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F)

def folio (r p : ℕ) (y : Output) :=
  tab (0,fun _ => 0) y.1 fun j => page r p (y.2 j)
abbrev records (y : Output) := folio (rows x) (pairs x) y

abbrev image (A : Selection (pairs x)) :=
  Builder.ticket (x:=scene x) (face x).symm A

theorem at_left (i : Dark x) :
    (face x (inl i)).1.val = i.val/2 := by
  have h := address_left x i
  let k := face x (inl i)
  change 2*k.1.val+leg k.2 = i.val at h
  change k.1.val = _
  unfold leg at h
  split at h <;> omega

theorem left_name (V : Selection (pairs x)) (j : Dark x) :
    inl j ∈ Builder.names (x:=scene x) (face x).symm V ↔ (face x (inl j)).1 ∈ V := by
  constructor
  · rintro ⟨i,h,b,u⟩
    have v := (face x).symm_apply_eq.mp u
    exact (congrArg Prod.fst v) ▸ h
  let k := face x (inl j)
  exact fun h => ⟨k.1,h,k.2,(face x).symm_apply_apply _⟩

theorem page_ticket (L : Ids) :
    touched (rows x+pairs x) (page (rows x) (pairs x) L) = image x (touched (pairs x) L) := by
  ext j
  let V := touched (pairs x) L
  rcases Builder.pair_cases (scene x) j with ⟨i,rfl⟩|⟨i,rfl⟩
  · have b := page_left (r:=rows x) (p:=pairs x) L (Builder.initialPair (scene x) i) i.isLt
    have e : Builder.initialPair (scene x) i ∈ image x V ↔
        inl i ∉ Builder.names (x:=scene x) (face x).symm V := Builder.old_ticket (x:=scene x) (face x).symm V i
    apply b.trans
    apply Iff.trans _ e.symm
    change tabulate (pairs x) L (i.val/2) ≠ true ↔ _
    rw [← at_left x i,tabulate_eq]
    apply Iff.trans _ (not_congr (left_name x V i)).symm
    simp [Incidence.bits,V]
  have b := page_right (r:=rows x) L (Builder.candidatePair (scene x) i) (p:=pairs x) i rfl
  have n : i ∈ V ↔ Builder.candidatePair (scene x) i ∈ image x V := by
    exact (Finset.ext_iff.mp (Builder.picks_ticket (x:=scene x) (face x).symm V) i).symm.trans (Builder.mem_picks _ _)
  exact b.trans n

theorem record_ticket (y : Output) (j : Fin y.1) :
    Builder.labels (scene x) y.1 (records x y) j = image x (labels (pairs x) y j) := by
  rw [Builder.labels,records,folio,tab_in _ _ j.isLt]
  exact page_ticket x _

theorem record_length (y : Output) (j : Fin y.1) :
    (records x y j.val).1 = (Builder.labels (scene x) y.1 (records x y) j).card := by
  rw [Builder.labels,records,folio,tab_in _ _ j.isLt]
  have h := compress_valid (rows x+pairs x) (written (rows x) (pairs x) (y.2 j.val))
  exact h.2.trans (congrArg Finset.card h.1.symm)

end NR15.Tier.Deal
