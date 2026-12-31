import Rank2.Forest.RankPanel
import Rank2.Forest.Splice

/-!
# Raw and completed reports of a line check
A failed rank check fixes two rows and one actual column. A self
obstruction can already be recorded with its protected column, since
the row proportionality test has succeeded on that branch.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit
open scoped Classical

variable {m p : ℕ} {K : Type} [Field K] {D B : Support m}
    {C : Mid m K} {R : EntryTable m p K} {b : Right m K} {v u : Probe p K}

inductive Challenge (B : Support m) (p : ℕ)
  | pass
  | sealed (s : Seal B (Fin p))
  | pair (i j : Line m) (d : Fin p) (hi : B i.1 = true) (hj : B j.1 = true)

namespace Challenge

def failed : Challenge B p → Bool
  | .pass => false
  | _ => true

def needed : Challenge B p → Support m
  | .pair i j _ _ _ => Internal.pairMask i.1 j.1
  | _ => fun _ => false

def close : (c : Challenge B p) → Option (Fin p) → Option (Seal B (Fin p))
  | .pass, _ => none
  | .sealed a, _ => some a
  | .pair i j d hi hj, some f => some (.two i j f d hi hj)
  | .pair .., none => none

def Has (R : EntryTable m p K) : Challenge B p → Option (Fin p) → Prop
  | .pair i j d _ _, some f => minor2 (actual R f) (actual R d) i j ≠ 0
  | .pair .., none => False
  | _, _ => True

def Valid (C : Mid m K) (R : EntryTable m p K) (v : Probe p K) :
    Challenge B p → Prop
  | .pass => Screen B C (R*v) R
  | .sealed a => ¬Screen B C (R*v) R ∧ Stamp.Valid (D := B) C R (.inner a)
  | .pair i j d _ _ => ∃ f, minor2 (actual R f) (actual R d) i j ≠ 0

variable {i j : Line m} {d : Fin p} {hi : B i.1 = true} {hj : B j.1 = true}
    {s : Challenge B p} {f : Option (Fin p)}

theorem valid_minor (hm : minor2 (R*u) (actual R d) i j ≠ 0) :
    Valid C R v (.pair i j d hi hj) := by
  rw [minor2_sum] at hm
  change ∃ c, minor2 (actual R c) (actual R d) i j ≠ 0
  by_contra! hn
  exact hm (Finset.sum_eq_zero (fun c _ => by rw [hn c,zero_mul]))

theorem Valid.exact (hs : s.Valid C R v) :
    s.failed = false ↔ Screen B C (R*v) R := by
  cases s with
  | pass => exact iff_of_true rfl hs
  | sealed a => exact iff_of_false (by simp [failed]) hs.1
  | pair i j d hi hj =>
    obtain ⟨c,hc⟩ := hs
    exact iff_of_false (by simp [failed]) (fun h => h.1.noRankTwo ⟨c,d,i,j,hi,hj,hc⟩)

theorem Has.closed (hf : s.Has R f) : (s.close f).isNone = !s.failed := by
  cases s <;> cases f <;> first | rfl | exact hf.elim

theorem Valid.completed (hs : s.Valid C R v) (hf : s.Has R f) {e : Seal B (Fin p)}
    (he : s.close f = some e) : Stamp.Valid (D := D) C R (.inner e) := by
  cases s with
  | pass => contradiction
  | sealed a =>
    change some a = some e at he
    cases Option.some.inj he
    exact hs.2
  | pair i j d hi hj =>
    cases f with
    | none => contradiction
    | some c =>
      change some (.two i j c d hi hj : Seal B (Fin p)) = some e at he
      cases Option.some.inj he
      rw [Stamp.Valid,Seal.guards,clear_cons,Test.value_single,minor_value]
      exact ⟨hf,Circuit.clear_nil⟩

theorem valid_self {i : Fin m} {d : Fin p} (hi : B i = true)
    (hl : OnLine B (R*v) (actual R)) (hn : col (actual R d) i ≠ 0)
    (hz : orient C (R*v) i i ≠ 0) :
    Valid C R v (.sealed (.self i d d hi)) := by
  refine ⟨fun hh => hz (hh.2 i hi),?_⟩
  rw [Stamp.Valid,Seal.guards,clear_cons,Test.value_single,outward_a]
  refine ⟨?_,Circuit.clear_nil⟩
  change orient C (actual R d) i i ≠ 0
  obtain ⟨a,ha⟩ := hl d
  have he : a ≠ 0 := fun e => hn (by rw [ha _ hi,e,zero_smul])
  unfold orient
  rw [ha _ hi,Matrix.mul_smul,smul_wedge,wedge_smul]
  exact mul_ne_zero he (mul_ne_zero he hz)

end Challenge
end Rank2.Forest
