import GMP.Panels.FrozenChart
import UMP.HIRecordedTrace
import UMP.HIHitShape

/-!
# Complete pairs on an individual stored path

Weight cancellation at one path already implies the pairing property.
The other path of a successful contact is unnecessary.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

def path (_h : FrozenChart G s t k a) (x : Node n m) := Routes.project (t.path x)

theorem auxiliary {v : Node n m × Node n m} {ds : List (Step2 (Node n m))}
    (seq : Reverse.Recorder.Allocated (config G.matrix s) ds)
    (mem : v ∈ Reverse.Recorder.names ds) :
    ∃ j : Fin (2*m+n+1), ∃ b, v = (.inr (.inr (j,b)),.inr (.inr (j,!b))) := by
  induction ds with
  | nil => simp [Reverse.Recorder.names] at mem
  | cons d ds ih =>
    simp only [Reverse.Recorder.names,List.map_cons,List.toFinset_cons,mem_insert] at mem
    rw [Reverse.Recorder.Allocated] at seq
    rcases mem with e|old
    · rw [e,seq.1,seq.2.1]
      exact ⟨Fin.ofNat _ ds.length,d.tipRow,rfl⟩
    · exact ih seq.2.2.2 old

include h

theorem dummy {v : Node n m × Node n m} (mem : v ∈ t.dummy) :
    ∃ j : Fin (2*m+n+1), ∃ b, v = (.inr (.inr (j,b)),.inr (.inr (j,!b))) := by
  have proof := Reverse.execute_paired h.hs (Nat.le_add_right _ n) k
  rw [h.done] at proof
  obtain ⟨ds,r,_⟩ := proof
  apply auxiliary (G := G) (s := s) (ds := ds) r.order
  have eq : Reverse.Recorder.names ds = t.dummy := r.pairs
  exact eq.symm ▸ mem

theorem path_paired (lab : t.labeled x = true) : Reverse.Paired (t.path x) := by
  intro i
  let w := fun v : Node n m =>
    (if v = .inl (i,false) then (1:ℤ) else 0) - (if v = .inl (i,true) then 1 else 0)
  have wts : (config G.matrix s).Weights w 0 := by
    constructor
    · rintro (x|x) hx <;> simp [config,Reverse.setup,w] at *
    · rintro (⟨j,b⟩|x) hx
      · cases b <;> by_cases e : j = i <;> simp [w,config,Reverse.setup,e]
      · cases hx
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have bal := (Reverse.seed (N := 2*m+n) (UMP.Cover.Blocks.table G.matrix s)).traceBalance
    (Reverse.setup_bank (Nat.le_add_right _ _)) wts tr x lab
  have nd := h.ok.2.2.1.simple _ lab
  rw [← List.sum_toFinset _ nd] at bal
  simp only [w,sum_sub_distrib,sum_ite_eq',List.mem_toFinset,Config.price,ite_self] at bal
  split_ifs at bal <;> simp_all

theorem path_mem {p : Fin m} (lab : t.labeled x = true) (b : Bool) :
    p ∈ h.path x ↔ (.inl (p,b)) ∈ t.path x := by
  rw [path,Routes.project_mem (h.ok.2.2.1.simple _ lab)]
  cases b
  · rfl
  · exact h.path_paired lab p

theorem path_size (lab : t.labeled x = true) : (h.path x).card = h.level x := by
  have paired := h.path_paired lab
  have eq : h.path x = UMP.Reserve.names (t.path x) := by
    ext p
    exact (h.path_mem lab false).trans (paired.names p false).symm
  rw [eq,h.labelled lab]
  exact paired.card (h.ok.2.2.1.simple _ lab) ((Config.history_core _ h.ok).mass _ lab)

end GMP.Panels.FrozenChart
