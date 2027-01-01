import FastLDMI.Audit.Matoya.Aliases
import FastLDMI.ReductionAudit.Semantics

/-! # Recovering the bounded signed operands from an annotated instruction -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Report ReductionAudit
variable [Field K] [DecidableEq K] {z : K → Bool}
variable {f : A → B} {a : Atom (arithmetic K ℚ) f} {x : A} {r t : Report K B}

theorem integer_bound {q : ℤ} {L : ℕ} (v : ReductionAudit.Fits L (q : ℚ)) :
    q.natAbs ≤ L := by
  obtain ⟨t,e,w⟩ := v
  exact (Int.cast_injective e : q = t).symm ▸ w

theorem make {L : ℕ} (z : K → Bool) (v : permitted L a x) :
    ∃ r, fire z a x r ∧ r.Fits L := by
  cases a
  case half => exact False.elim v
  case plus =>
    rcases x with ⟨a,b⟩
    dsimp only [permitted] at v
    obtain ⟨⟨i,rfl,hi⟩,⟨j,rfl,hj⟩,h⟩ := v
    refine ⟨result (.plus i j),⟨i,j,rfl,rfl⟩,?_⟩
    change ReductionAudit.Fits L ((i : ℚ) + (j : ℚ)) at h
    rw [← Int.cast_add] at h
    exact single_fits.mpr ⟨hi,hj,integer_bound h⟩
  case minus =>
    rcases x with ⟨a,b⟩
    dsimp only [permitted] at v
    obtain ⟨⟨i,rfl,hi⟩,⟨j,rfl,hj⟩,h⟩ := v
    refine ⟨result (.minus i j),⟨i,j,rfl,rfl⟩,?_⟩
    change ReductionAudit.Fits L ((i : ℚ) - (j : ℚ)) at h
    rw [← Int.cast_sub] at h
    exact single_fits.mpr ⟨hi,hj,integer_bound h⟩
  case le =>
    rcases x with ⟨a,b⟩
    dsimp only [permitted] at v
    obtain ⟨⟨i,rfl,hi⟩,⟨j,rfl,hj⟩⟩ := v
    exact ⟨_,⟨i,j,rfl,rfl⟩,single_fits.mpr ⟨hi,hj⟩⟩
  case view d =>
    exact ⟨single (d.bits x) .alias,⟨d.encode_bits x,rfl,rfl⟩,single_fits.mpr trivial⟩
  case pack d =>
    exact ⟨single (d.pack x) .alias,⟨d.unpack_pack x,rfl,rfl⟩,single_fits.mpr trivial⟩
  case unpack d =>
    exact ⟨single (d.unpack x) .alias,⟨d.pack_unpack x,rfl,rfl⟩,single_fits.mpr trivial⟩
  all_goals simp only [fire]
  all_goals exact ⟨_,rfl,single_fits.mpr trivial⟩

theorem recover {L : ℕ} {u : Execution B} (e : ZeroOracle z) (h : a.Fires x u)
    (v : permitted L a x) : ∃ r, fire z a x r ∧ r.erase = u ∧ r.Fits L := by
  obtain ⟨r,g,t⟩ := make z v
  exact ⟨r,g,((a.fires_iff x _).mp (g.erase e)).trans ((a.fires_iff x _).mp h).symm,t⟩

end FastLDMI.Audit.Matoya
