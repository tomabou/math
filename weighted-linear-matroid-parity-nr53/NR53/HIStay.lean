import NR53.HISemantics
import NR53.ConductBound

/-! Instantiating the scan invariant with a completed dictionary.
Maintain the current inventory as part of the induction, so the slot
estimate holds at a hit as well as at a full negative result. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}

section

abbrev cfg (J : Selection p) (S : Selection r) (N : ℕ) := UMP.HI.Reverse.setup J S N

def workset (M : Three.Data J S F) (N : ℕ) :=
  let c := cfg J S N
  c.stocked (c.Context (c.History (fill M (N+1))))

omit [DecidableEq F] in
theorem table_support (M : Three.Data J S F) (N : ℕ)
    (x y : Vertex p r (N+1)) (h : Adj (fill M (N+1)) x y) :
    x ∈ (cfg J S N).roots ∨ x ∈ (cfg J S N).input := by
  rcases x with ⟨i,b⟩|i|i
  · exact .inr (mem_input i b)
  · have hi : i ∈ S := by
      by_contra u
      rcases y with ⟨l,b⟩|l|l <;> simp [Adj,fill,u] at h
    left
    simp [cfg,UMP.HI.Reverse.setup,hi]
  · rcases y with ⟨l,b⟩|l|l <;> simp [Adj,fill] at h

theorem stay (M : Three.Data J S F) (cap : 2*p ≤ N) :
    (cfg J S N).Invariant (workset M N) := by
  let c := cfg J S N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have rules := (seed (N := N) M).rankRules (setup_bank cap) (table_support M N)
  have inv := (rules.search (setup_bank cap) ne setup_lines.inv).invariant (setup_bank cap) ne
  refine ⟨fun s u => inv.core s u.1,fun s u => inv.space s u.1,?_,?_⟩
  · intro s k h i j u v a
    exact inv.shape ⟨⟨a.good.1,a.fits,a.edge,a.free⟩,a.cursor⟩
  · intro s k t m
    have step := forget_stock m
    refine ⟨inv.safe step,?_⟩
    have g := m.ready.good.2
    cases step with
    | grow scan _ _ _ input un _ =>
      have line := (inv.core s scan.good).virgin input un
      exact g.discover (List.mem_of_getElem? input) line.2.1 _
    | blossom => exact g.merge

theorem begins (M : Three.Data J S F) (N : ℕ) :
    workset M N ((cfg J S N).start (fill M (N+1))) :=
  ⟨⟨(seed M).history,Supply.start _ _ (by intro i b; simp [cfg,UMP.HI.Reverse.setup])
    (by rintro i b (⟨l,j⟩|z|d) <;> simp [cfg,Adj,fill,UMP.HI.Reverse.setup]),.start _ _,.start _ _⟩,Inventory.start _ _⟩

theorem ready (M : Three.Data J S F) (cap : 2*p ≤ N) :
    (cfg J S N).model.Ready (workset M N) 0 ((cfg J S N).start (fill M (N+1))) := by
  have inv := stay M cap
  have a := inv.core _ (begins M N)
  have tab := a.readout (t := (cfg J S N).start (fill M (N+1))) (fun _ l => l) (fun _ _ e => e)
  exact Model.initial (begins M N)
    ((Model.Bins.of_table tab.read a.good inv.paths.width tab.input).fits a.bi tab.old)

end

/-! The active names on the two sides have different budgets. The first
input prefix is needed precisely when scanning from an odd level. -/
section
open Cursor

def full (M : Three.Data J S F) (N k : ℕ) :=
  (cfg J S N).before (fill M (N+1)) k

theorem equal_schedule (M : Three.Data J S F) (cap : 2*p ≤ N) (k : ℕ) :
    (schedule (UMP.Stored.pack M) N k).1 = full M N k := by
  rw [schedule,UMP.Stored.unpack_pack,measured,Model.Span.countRounds_val]
  exact (stay M cap).rounds_same (begins M N) (ready M cap).fits _

theorem totals (M : Three.Data J S F) (cap : 2*p ≤ N) (k : ℕ) :
    Model.Span.total k 0 (full M N k).state.vl.size ≤ 2*J.card+S.card ∧
    Model.Span.total k 1 (full M N k).state.vl.size ≤ 2*p := by
  have inv := stay M cap
  obtain ⟨cover,pool,g⟩ := inv.allocated (begins M N) k
    (fun t h => h.2.stock (inv.space t h) off_input) (fun _ h => h.2.pool)
    (fun y hy => (setup_lines.distinct _ hy).symm)
  obtain ⟨rows,cols⟩ := initial_parts (s := J) (Z := S) (N := N) (fill M (N+1))
  rw [input_size] at cols
  exact ⟨(g.total_le cover pool k 0).trans rows,(g.total_le cover pool k 1).trans cols⟩

theorem scan_budget (M : Three.Data J S F) (cap : 2*p ≤ N) (k : ℕ)
    (size : 2*J.card+S.card = r) (hr : 0 < r) (hk : k ≤ r) :
    effort (2*p) r k (full M N k).state.vl.size ≤ 9*r*(r+2*p) := by
  obtain ⟨e,o⟩ := totals M cap k
  exact effort_bound _ _ _ hr hk (e.trans_eq size) o

theorem ordering (M : Three.Data J S F) (cap : 2*p ≤ N)
    (size : 2*J.card+S.card = r) {t : UMP.HI.State (Vertex p r (N+1)) F}
    (ok : workset M N t) (i j : ℕ) (h : (cfg J S N).model.Free t k i j)
    (n : j < (cfg J S N).input.length) :
    j < frontSize (cfg J S N).input.length r k := by
  by_cases z : k%2 = 0
  · simpa [frontSize,z] using n
  rw [frontSize,ite_eq_right z,← size]
  obtain ⟨x,y,slot,inp,_,w⟩ := h
  have a := (stay M cap).core t ok
  have b := a.good.side _ _ (VL.member slot)
  have e := a.bi.flip (edge_iff.mp w)
  have u : (cfg J S N).base x = false := Bool.eq_false_iff.mpr (b.not.mpr z)
  exact sorted j y inp (Bool.eq_true_of_not_eq_false (fun l => e (u.trans l.symm)))

end

end NR53.Ordinary.HI
