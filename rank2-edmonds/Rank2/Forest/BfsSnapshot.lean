import Rank2.Forest.BfsGather
import Rank2.Forest.Contract

/-! A finite snapshot of the contraction, with proofs that its fields
can be used directly in constructing the successor state. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

variable {I : Type} {F : Atlas m I} {P : Plan F} {h : P.Legal}
    {u v : Fin m} {i : I}

structure Snapshot (h : P.Legal) where
  names : Labels m
  index : Ledger m
  exact : Result P.link names
  claims : Recorded (sheet h) names (List.finRange m) index

namespace Snapshot
variable (a : Snapshot h) (r : P.Roots)

include a in
theorem owns (hv : P.area r v = true) (hi : F.set i v = true) :
    P.area r (F.tree i).root = true := by
  have he : h.home i = r := Subtype.ext
    (((a.exact.area _ _).mp (h.keeps i v hi)).symm.trans ((a.exact.area _ _).mp hv))
  rw [← he]
  exact h.home_mem _

theorem locks (hc : (a.index r).locked.1 = true) :
    F.active (a.index r).locked.2 = true := by
  obtain ⟨_,_,hh⟩ := (a.claims.locked r).used hc
  cases he : F.active (a.index r).locked.2
  · dsimp only at hh
    rw [sheet_off h he] at hh
    contradiction
  · rfl

theorem locked (hc : (a.index r).locked.1 = true) :
    let i := h.old.owner _ (a.locks r hc)
    P.locked i = true ∧ P.area r (F.tree i).root = true := by
  obtain ⟨_,ht,hh⟩ := (a.claims.locked r).used hc
  have hi := h.old.owner_mem _ (a.locks r hc)
  dsimp only at hh
  rw [sheet_on h hi] at hh
  exact ⟨hh,a.owns r ((a.exact.area _ _).mpr ht) hi⟩

theorem locked_iff : (a.index r).locked.1 = true ↔ P.fromLocked r := by
  constructor
  · intro hc
    exact ⟨_,a.locked r hc⟩
  · rintro ⟨i,hi,hr⟩
    apply (a.claims.locked r).all (F.tree i).root
    exact ⟨List.mem_finRange _,(a.exact.area _ _).mp hr,by
      dsimp only
      rw [sheet_on h (F.tree i).mem]
      exact hi⟩

theorem exterior (hc : (a.index r).outer.1 = true) :
    F.active (a.index r).outer.2 = true := by
  obtain ⟨_,_,hh⟩ := (a.claims.outer r).used hc
  cases he : F.active (a.index r).outer.2
  · simp [out,sheet_off h he,quiet] at hh
  · rfl

theorem outer (hc : (a.index r).outer.1 = true) :
    let i := h.old.owner _ (a.exterior r hc)
    ∃ u v, P.outer i = some (u,v) ∧ P.area r u = true ∧ P.area r v = false := by
  obtain ⟨_,ht,hh⟩ := (a.claims.outer r).used hc
  let i := h.old.owner _ (a.exterior r hc)
  have hi := h.old.owner_mem _ (a.exterior r hc)
  have hr := a.owns r ((a.exact.area _ _).mpr ht) hi
  cases he : P.outer i with
  | none =>
    change P.outer (h.old.owner _ (a.exterior r hc)) = none at he
    simp [out,sheet_on h hi,record,he] at hh
  | some t =>
    obtain ⟨b,c⟩ := t
    refine ⟨b,c,he, Plan.inherit i _ hr b (h.outer i b c he).1,?_⟩
    change P.outer (h.old.owner _ (a.exterior r hc)) = some (b,c) at he
    simp [out,sheet_on h hi,record,he,ht] at hh
    exact Bool.eq_false_iff.mpr (fun hx => hh ((a.exact.area r c).mp hx))

theorem outer_iff : (a.index r).outer.1 = true ↔ P.fromOutside r := by
  constructor
  · intro hc
    exact ⟨_,a.outer r hc⟩
  · rintro ⟨i,u,v,he,hu,hv⟩
    have hr := (a.exact.area r u).mp hu
    have hn : (a.names v).root ≠ r.val := by
      intro e
      have hh := (a.exact.area r v).mpr e
      rw [hv] at hh
      contradiction
    apply (a.claims.outer r).all u
    exact ⟨List.mem_finRange _,hr,by
      simp [out,sheet_on h (h.outer _ _ _ he).1,record,he,hr,hn]⟩

theorem stay_info (hc : (a.index r).keep = true) (hv : P.area r v = true) :
    F.active v = true ∧ (sheet h v).home = (sheet h r).home := by
  have hr := (a.exact.area r v).mp hv
  have he := (a.claims.keep r).mp hc v (List.mem_finRange _) hr
  simpa [stay,sheet_live,hr] using he

theorem existing (hc : (a.index r).keep = true) : F.active r = true :=
  (a.stay_info r hc ((mem ..).mpr (.refl ..))).1

theorem same (hc : (a.index r).keep = true) :
    F.set (h.old.owner _ (a.existing r hc)) = P.area r := by
  have hi := h.old.owner_mem _ (a.existing r hc)
  have hr := a.owns r ((mem ..).mpr (.refl ..)) hi
  funext v
  refine Bool.eq_iff_iff.mpr ⟨Plan.inherit _ _ hr v,?_⟩
  intro hv
  obtain ⟨ht,he⟩ := a.stay_info r hc hv
  have hj := h.old.owner_mem _ ht
  rw [sheet_on h hi,sheet_on h hj] at he
  change (F.tree _).root = (F.tree _).root at he
  have he' : h.old.owner _ ht = h.old.owner _ (a.existing r hc) := by
    apply h.old.unique (F.tree _).mem
    rw [he]
    exact (F.tree _).mem
  rwa [← he']

theorem kept (he : F.set i = P.area r) : (a.index r).keep = true := by
  apply (a.claims.keep r).mpr
  intro v _ hv
  have h₁ : F.set i v = true := he.symm ▸ (a.exact.area r v).mpr hv
  have h₂ : F.set i r = true := he.symm ▸ (mem ..).mpr (.refl ..)
  simp [stay,hv,sheet_on h h₁,sheet_on h h₂,record]

end Snapshot

end Rank2.Forest.Bfs
