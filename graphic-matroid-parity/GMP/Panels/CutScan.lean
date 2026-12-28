import GMP.Panels.CutTick

/-!
# Already inactive ranks are omitted on output

The input may already have been changed at the ranks processed
by the first part of the scan. Only agreement on the suffix matters.
-/

namespace GMP.Panels.Cuts

open GMP.Cost

variable {a b : Links} {e i j k len : ℕ} {xs : List ℕ}

def visible (a : Links) (xs : List ℕ) := xs.filter fun x => decide (Live a x)

theorem added_visible (a : Links) (xs : List ℕ) (r : Array ℕ) (i : ℕ) :
    (added a i r).toList ++ visible a xs = r.toList ++ visible a (i::xs) := by
  by_cases live : Live a i <;> simp [added,visible,live]

theorem bill_le (a : Links) (i : ℕ) : bill a i ≤ 16 := by
  unfold bill; split <;> decide

structure Scanned (a b : Links) (r : Array ℕ) (xs : List ℕ) (e k : ℕ) (z : Run State) : Prop where
  stop : z.1.1 = (e,k)
  change : Crossed b z.1.2.1 xs
  array : z.1.2.2.toList = r.toList ++ visible a xs
  price : z.2 ≤ 19*xs.length+4

theorem Segment.run (p : Segment a e i xs k) (nodup : xs.Nodup)
    (space : ∀ x ∈ xs, x < b.size) (same : ∀ x ∈ xs, read b x = read a x)
    (limit : xs.length < len) (j : ℕ) (r : Array ℕ) :
    Scanned a b r xs e k (Cuts.run len j ((e,i),b,r)) := by
  induction p generalizing b j r len with
  | done le =>
    cases len with
    | zero => omega
    | succ n =>
      rw [run_done b r j n le]
      exact ⟨rfl,⟨rfl,by simp,fun _ _ => rfl⟩,by simp [visible],le_rfl⟩
  | @next i k xs lt _ ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nodup
    have e := same i List.mem_cons_self
    have ok := space i List.mem_cons_self
    have eq : jump b i = jump a i := by simp only [jump,Live,e]
    have eq' : added b i r = added a i r := by simp only [added,Live,e]
    cases len with
    | zero => omega
    | succ len =>
      have pos (x : ℕ) (m : x ∈ xs) : x < (scanned b i).size := by
        rw [scanned,Array.size_setIfInBounds]
        exact space _ (List.mem_cons_of_mem i m)
      have stable (x : ℕ) (m : x ∈ xs) : read (scanned b i) x = read a x := by
        have ne : i ≠ x := by rintro rfl; contradiction
        rw [read_scan,ite_eq_right (fun h => ne h.1),same _ (List.mem_cons_of_mem i m)]
      have tail := ih distinct pos stable (len := len)
        (by rw [List.length_cons] at limit; omega) (j+1) (added a i r)
      rw [run_step b r j len lt]
      simp only [eq,eq']
      refine ⟨tail.stop,tail.change.cons ok,tail.array.trans (added_visible _ _ _ _),?_⟩
      have := tail.price
      have := bill_le b i
      dsimp only
      rw [List.length_cons,Nat.mul_succ]
      omega

end GMP.Panels.Cuts
