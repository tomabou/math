import FastLDMI.PressAudit.Visit

/-! All columns processed in a single matrix, in scan order. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder Scan.Machine.Code
variable [DecidableEq W] [Zero K]
    {p : Pass U W K} {f : (U → K) → Pulse (Heavy.Signal U K)}

structure Frame (U W K : Type) where
  matrix : Matrix U W K
  directory : W → Option (Head K)
  time : ℕ

/-- Only the current matrix and source directory pass to the next
iteration. The returned time is not used by any step. -/
def sweep (p : Pass U W K) (X : Matrix U W K) (u : W → Option (Head K)) :
    List W → Frame U W K
  | [] => ⟨X,u,0⟩
  | j :: l =>
    let r := p X j
    let t := sweep p r.value.1.matrix (Function.update u j (some r.value.2)) l
    ⟨t.matrix,t.directory,r.cost+4+t.time⟩

def Holds (X : Matrix U W K) (u : W → Option (Head K)) (j : W) (s : Heavy.Signal U K) :=
  Xᵀ j = s.1 ∧ ∃ b, u j = some b ∧ unshift b = s.2

omit [DecidableEq W] [Zero K] in
private theorem visits_eq (l : List W) (g h : W → ℕ) (e : ∀ i ∈ l, g i = h i) :
    visits g l = visits h l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [visits,visits,e i List.mem_cons_self,ih (fun j m => e j (List.mem_cons_of_mem i m))]

theorem swept (h : Local p f) (X : Matrix U W K) (u : W → Option (Head K))
    (l : List W) (d : l.Nodup) :
    let z := sweep p X u l
    z.time = visits (fun i => (site f X i).time) l ∧
    (∀ i ∈ l, Holds z.matrix z.directory i (site f X i).val) ∧
    (∀ i ∉ l, z.matrixᵀ i = Xᵀ i ∧ z.directory i = u i) := by
  induction l generalizing X u with
  | nil => exact ⟨rfl,fun _ e => (List.not_mem_nil e).elim,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons j l ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp d
    let r := p X j
    let Y := r.value.1.matrix
    let b := Function.update u j (some r.value.2)
    obtain ⟨t,a,c⟩ := ih Y b d
    obtain ⟨e,o⟩ := h X j
    obtain ⟨v,w⟩ := (denotes_iff ..).mp o
    have same (i : W) (n : i ≠ j) : Yᵀ i = Xᵀ i := funext (e.2 i n)
    have later (i : W) (m : i ∈ l) : site f Y i = site f X i :=
      site_eq f (same i (fun q => fresh (q ▸ m)))
    rw [sweep,visits]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [w,t,visits_eq l (fun i => (site f Y i).time) (fun i => (site f X i).time)
        (fun i m => congrArg Pulse.time (later i m))]
    · intro i m
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨x,y⟩ := c i fresh
        have z : Yᵀ i = r.value.1.view := by
          change Yᵀ i = Yᵀ r.value.1.atCol
          rw [show r.value.1.atCol = i from e.1]
        exact ⟨x.trans (z.trans (congrArg Prod.fst v)),
          r.value.2,y.trans (Function.update_self ..),congrArg Prod.snd v⟩
      · rw [← later i m]
        exact a i m
    · intro i m
      obtain ⟨u,v⟩ : i ≠ j ∧ i ∉ l := by simpa using m
      obtain ⟨x,y⟩ := c i v
      exact ⟨x.trans (same i u),y.trans (Function.update_of_ne u _ _)⟩

end
end FastLDMI.PressAudit
