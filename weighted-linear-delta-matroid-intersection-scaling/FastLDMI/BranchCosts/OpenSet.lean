import FastLDMI.BranchCosts.Seek

/-! Substitute the conditional jumps into the child search, then the complete availability table. -/

namespace FastLDMI.BranchCosts
open LDMI Arms Arms.Dag Audit.Sites

variable {V K : Type} [DecidableEq V]

def routeBit (M : Mask V) (bit : V → Bool) (u : V → V) (i : ℕ) :
    ℕ → List (Channel V K) → Measured Bool
  | _,[] => ⟨false,steps [.read,.jump,.write]⟩
  | l,Z::N =>
    let stop := l+(Z.o.api.width+1)
    let part := steps [
      .read,.read,.jump,.read,.write,.read,.read,.add,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.read,.jump]
    if i < stop then
      if i = l then
        let t := blocked M bit u Z.o.pivot
        ⟨!t.result,part + t.time + steps [.read,.write]⟩
      else
        let a := l+Z.o.api.width-i
        let t := seek M (.keyed Z.keys) bit u Z.o a Z.keys.rows
        ⟨!(Z.o.omitColumn a || t.result),part+
          steps [.read,.read,.add,.add,.read,.jump,.write,.write]+
            (t.time+steps [.read,.read,.jump,.read,.write,.write,.write])⟩
    else
      let t := routeBit M bit u i stop N
      ⟨t.result,part+steps [.read,.jump,.write]+t.time⟩


theorem routeBit_refines (M : Mask V) (bit : V → Bool) (u : V → V) (i l : ℕ)
    (N : List (Channel V K)) :
    refines (routeBit M bit u i l N) (chooseBit M bit u i l N) := by
  induction N generalizing l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons Z N ih =>
    rw [refines,routeBit,chooseBit]
    split
    · split
      · exact ⟨rfl,le_rfl⟩
      · obtain ⟨e,t⟩ := seek_refines M (.keyed Z.keys) bit u Z.o (l+Z.o.api.width-i) Z.keys.rows
        exact ⟨by simp only [e],Nat.add_le_add_left (Nat.add_le_add_right t _) _⟩
    obtain ⟨e,t⟩ := ih (l+(Z.o.api.width+1))
    exact ⟨e,Nat.add_le_add_left t _⟩

def active (M : Mask V) (bit : V → Bool) (u : V → V)
    (N : List (Channel V K)) (n : ℕ) : Measured (Finset (Fin n)) :=
  let x := bitTable n (fun i => routeBit M bit u i.val 0 N)
  ⟨Finset.univ.filter (fun i => x.result i),x.time⟩

theorem active_refines (M : Mask V) (bit : V → Bool) (u : V → V)
    (N : List (Channel V K)) (n : ℕ) :
    refines (active M bit u N n) (maskBits M bit u N n) := by
  simp only [refines,active,maskBits,bitTable_exact]
  constructor
  · ext i
    simp only [Finset.mem_filter,(routeBit_refines M bit u i.val 0 N).1]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
    Nat.add_le_add_left (routeBit_refines M bit u i.val 0 N).2 _) _

theorem openSet_refines {d : Axis V} {M : Mask V} {bit : V → Bool}
    {N : List (Channel V K)} {s D : Finset V} (u : V → V) (n : ℕ)
    (a : M.Shows s) (b : ∀ i, bit i = true ↔ i ∈ D) (v : Channels N)
    (w : Audit.Sites.Ordered d (bundles N)) :
    refines (active M bit u N n) (TJ.Loom.openSet d s D u (Audit.Sites.blocks (bundles N)) n) := by
  rw [← open_exact _ _ _ _ w,← maskBits_exact _ _ a b v]
  exact active_refines ..

end FastLDMI.BranchCosts
