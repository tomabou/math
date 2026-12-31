import Rank2.Forest.BudgetLevel
import Rank2.Forest.Swing

/-! Materialize the frozen flags of the contracted state. A vertex
only needs the old flag and the flag of its unique old owner. The
latter address was read out by the preceding BFS. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Draft

variable {m p : ℕ} {Y : Memory m p} {J : Journal Y} {P : Draft J}

theorem lookup_set (z : P.Report) (a : Fin m → Fin 2) (r : P.Nodes) (v : Fin m) :
    (contract z a).forest.set r v = true ↔ (P.snapshot.names v).root = r.val :=
  P.snapshot.exact.area r v

theorem lookup_owner (z : P.Report) (a : Fin m → Fin 2) (v : Fin m) (hv : P.D v = true) :
    ((contract z a).cover.owner v hv).val = (P.snapshot.names v).root :=
  ((lookup_set z a _ v).mp ((contract z a).cover.owner_mem v hv)).symm

theorem lookup_home (P : Draft J) (i : Y.nodes) :
    (P.home i).val = (P.snapshot.names (Y.forest.tree i).root).root :=
  ((P.snapshot.exact.area _ _).mp (P.legal.home_mem i)).symm

end Draft

namespace BudgetCode

open Charge Bfs.Device

variable {m p : ℕ} {Y : Memory m p} {A : Wire} {K : Type} [Field K] [DecidableEq K]

/-- Only vertices already active can acquire a new lock here. -/
def lockBit (J : Journal Y) (v : Fin m) : Bool :=
  if h : Y.forest.active v then J.frozen (Y.cover.owner v h) else false

theorem freeze_at (J : Journal Y) (v : Fin m) :
    freeze Y.forest Y.frozen J.frozen v =
      (if Y.frozen v then true else lockBit J v) := by
  have hh : (∃ i, J.frozen i = true ∧ Y.forest.set i v = true) ↔ lockBit J v = true := by
    constructor
    · rintro ⟨i,hi,h⟩
      have hv := Y.cover.inside i v h
      rw [lockBit,dite_eq_left hv,Y.cover.unique (Y.cover.owner_mem v hv) h,hi]
    intro h
    unfold lockBit at h
    split at h
    · next hv => exact ⟨_,h,Y.cover.owner_mem v hv⟩
    contradiction
  apply Bool.eq_iff_iff.mpr
  cases he : Y.frozen v <;> simp [freeze,he,hh]

abbrev Marks (Y : Memory m p) := Table Y.nodes Flag

def locks (J : Journal Y) : Code A (Marks Y) := .tab fun i => .flag (J.frozen i)

def mark (Y : Memory m p) (v : Fin m) : Code (Both A (Marks Y)) Flag :=
  .cond (.flag (Y.frozen v)) (.flag true)
    (if h : Y.forest.active v then .atIdx .snd (Y.cover.owner v h) else .flag false)

theorem mark_ok (g : Gauge K) (x : A K) (J : Journal Y) (v : Fin m) :
    Meets ((mark (A:=A) Y v).run (height g) (x,J.frozen))
      (freeze Y.forest Y.frozen J.frozen v) 4 0 := by
  rw [freeze_at]
  refine choose_ok (a:=1) (b:=1) (c:=2) ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩ ?_
  unfold lockBit
  split
  · exact ⟨rfl,le_rfl,le_rfl⟩
  · exact ⟨rfl,(by decide : 1 ≤ 2),le_rfl⟩

def frozenFlags (J : Journal Y) : Select A (Support m) :=
  .keep (locks J) ((Flow.readFlags (mark Y)).bind fun out => .send out .fst)

theorem flags_ok (g : Gauge K) (x : A K) (J : Journal Y) :
    Selects g (frozenFlags J) x (fun d => d = freeze Y.forest Y.frozen J.frozen) (8*m) 0 := by
  have hl : Meets ((locks J).run (height g) x) J.frozen (Fintype.card Y.nodes*3) 0 :=
    Code.tab_meets (w:=1) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have ht := read_flags (mark_ok g x J)
  rw [Fintype.card_fin] at ht
  refine (Arrives.keep hl (Arrives.bind (v:=0) (b:=0) ht ?_)).weaken ?_ le_rfl
  · rintro d _ ⟨h,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨h,rfl⟩
  have := Y.cover.bound.trans (Charge.count_le _)
  omega

end BudgetCode
end Rank2.Forest
