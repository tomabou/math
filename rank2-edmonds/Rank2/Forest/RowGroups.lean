import Rank2.Forest.RowLevels

/-! All three groups of old and new component representatives are
selected by a scan. In particular a new component has no continuing
representative precisely when it receives no old undisturbed label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace Epoch.RowDirectory

open BudgetCode Bfs.Device Charge

variable {m p : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s}

def queued (D : Swing e) := touched (Z:=D.Z) D.home e.flight.changes

def mark (D : Swing e) (i : s.Y.nodes) : Code A Flag :=
  .cond (.flag (decide (i ∈ e.flight.changes))) (.flag true)
    (.cond (.flag (Meter.same D.H i))
      (.cond (.flag (s.Y.forest.selected i)) (.flag (!D.Z.forest.selected (D.home i))) (.flag false))
      (.flag true))

theorem marked_ok (g : Gauge K) (x : A K) (D : Swing e) (i : s.Y.nodes) :
    Meets ((mark D i).run (height g) x) (decide (i ∈ queued D)) 7 0 := by
  have hs : Meter.same D.H i = true ↔
      s.Y.forest.set i = D.Z.forest.set (D.home i) := Meter.same_iff _ _
  have he : decide (i ∈ queued D) =
      (if decide (i ∈ e.flight.changes) then true else
        if Meter.same D.H i then
          if s.Y.forest.selected i then !D.Z.forest.selected (D.home i) else false
        else true) := by
    apply Bool.eq_iff_iff.mpr
    by_cases h : i ∈ e.flight.changes <;> cases hk : Meter.same D.H i <;>
      cases hl : s.Y.forest.selected i <;>
      simp [queued,touched,marked,growing,lost,h,← hs,hk,hl]
  rw [he]
  exact choose_ok (a:=1) (b:=1) ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩
    (choose_ok (a:=1) (c:=1) ⟨rfl,le_rfl,le_rfl⟩
      (choose_ok (a:=1) (b:=1) (c:=1) ⟨rfl,le_rfl,le_rfl⟩
        ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩) ⟨rfl,le_rfl,le_rfl⟩)

def filterMask {I : Type} [Fintype I] (test : I → Code A Flag) : Select A (Finset I) :=
  (QueueOrder.filter test Finset.univ.toList).bind fun l => .label l.toFinset

theorem filter_ok {I : Type} [Fintype I] [DecidableEq I] {g : Gauge K} {x : A K}
    {test : I → Code A Flag} {w : ℕ} {U : Finset I}
    (ht : ∀ i, Meets ((test i).run (height g) x) (decide (i ∈ U)) w 0)
    (hc : Fintype.card I ≤ m) :
    Selects g (filterMask test) x (fun u => u = U) (m*(w+1)) 0 := by
  have h := QueueOrder.filtered ht Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ] at h
  refine (h.map ?_).weaken (Nat.mul_le_mul_right _ hc) le_rfl
  rintro _ rfl
  ext i
  simp

def unpaired (D : Swing e) := novel (Z:=D.Z) D.home e.flight.changes

def missing (D : Swing e) (U : Finset s.Y.nodes) : Select A (Finset D.Z.nodes) :=
  (GroupWrite.select m (fun i => .addr (D.home i)) (fun i => .flag (decide (i ∉ U)))).bind
    fun f => .label (Finset.univ.filter fun j => (f j).isNone)

theorem missing_ok (g : Gauge K) (x : A K) (D : Swing e) :
    Selects g (missing D (queued D)) x (fun t => t = unpaired D) (47*m*levels m) 0 := by
  have ht := GroupWrite.selected (owner:=D.home) (ok:=fun i => i ∉ queued D) (g:=g) (x:=x)
    (r:=fun i => .addr (D.home i)) (q:=fun i => .flag (decide (i ∉ queued D)))
    (size_nodes s.Y) (size_nodes D.Z)
    (fun _ => ⟨rfl,(by decide : 1 ≤ 12),le_rfl⟩) (fun _ => ⟨rfl,(by decide : 1 ≤ 24),le_rfl⟩)
  refine ht.map ?_
  intro f hf
  ext j
  have h := hf j
  simp only [unpaired,novel,Finset.mem_filter,Finset.mem_univ,true_and]
  cases he : f j with
  | none =>
    rw [he] at h
    exact ⟨fun _ ⟨i,hi,he⟩ => h i hi he,fun _ => rfl⟩
  | some i =>
    rw [he] at h
    exact ⟨by simp,fun hz => (hz ⟨i,h⟩).elim⟩

end Epoch.RowDirectory
end Rank2.Forest
