import GMP.Time.Search.VEBBase

/-!
# An inclusive predecessor query takes O(log log N) primitive steps
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

variable {a : Array ℕ} {s : Sparse} {h p x : ℕ} {S : Set ℕ}

theorem predCore_spec (pw : Powers a h) (nz : p ≠ 0)
    (v : Tree s.value p h S) (hx : x < radix h) (e : Has S x) :
    ∃ y d, predCore h ((a,s),h,p,x) = (((a,s),y),d) ∧ Best S x y ∧ d ≤ 58+137*h := by
  induction h generalizing p x S with
  | zero => exact bounded v a e
  | succ h ih =>
    let b := radix h
    let T := cut S (s.value p)
    have hb := radix_pos h
    change x < b*b at hx
    have hi := hi_lt hx
    have here := v.family.parts (x/b) hi
    have low (i : ℕ) : sector p (radix h) i ≠ 0 := by
      have := lower p (radix h) i
      omega
    rw [core_step]
    by_cases present : Has (bucket b T (x/b)) (x%b)
    · have test := local_eq (x:=x) pw.previous nz (there_yes (here.head.has.mp present))
      obtain ⟨y,d,r,g,fee⟩ := ih pw.previous (low _) here (Nat.mod_lt _ hb) present
      have best := (g.localize hb).uncut v.head
      dsimp only [b] at r best
      refine ⟨_,53+(d+8+1)+1,?_,best,by omega⟩
      simp only [test,r,return_local]
    have no := there_no (show ¬(0 < s.value (sector p b (x/b+1)) ∧
      s.value (sector p b (x/b+1)) ≤ x%b+1) from mt here.head.has.mpr present)
    have up := v.family.summaryTree
    by_cases earlier : Earlier (summary b T) (x/b)
    · have test := earlier_eq (x:=x) pw.previous nz no (there_yes (up.head.earlier.mp earlier))
      have smaller : x/b-1 < radix h := (Nat.sub_le _ _).trans_lt hi
      obtain ⟨i,d,r,g,fee⟩ := ih pw.previous (low _) up smaller earlier.pre
      have earlier_index := g.le.trans_lt smaller
      have best := (g.from_summary hb present earlier (v.family.parts i earlier_index).head).uncut v.head
      dsimp only [b] at r best
      refine ⟨_,88+(d+47+1)+1,?_,best,by omega⟩
      simp only [test,r,return_earlier]
    have fail := there_no (show ¬(0 < s.value (sector p b 0) ∧
      s.value (sector p b 0) ≤ x/b) from mt up.head.earlier.mpr earlier)
    have test := least_at (x:=x) pw.previous nz no fail
    obtain ⟨y,r⟩ := finished (a,s) h
    refine ⟨_,113+(58+6*h+2+1)+1,?_,v.head.fallback e hb present earlier,by omega⟩
    simp only [test,r,return_old]

theorem predecessor_spec (pw : Powers a h) (nz : p ≠ 0)
    (v : Tree s.value p h S) (hx : x < radix h) (e : Has S x) :
    ∃ y d, predecessor ((a,s),h,p,x) = (((a,s),y),d) ∧ Best S x y ∧ d ≤ 65+151*h := by
  obtain ⟨y,d,r,g,fee⟩ := predCore_spec pw nz v hx e
  refine ⟨y,d+7+14*h,?_,g,by omega⟩
  unfold predCore at r
  simp only [predecessor,StackLoop.run_eq,r]

end GMP.Search.VEB

