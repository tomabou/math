import WLMI.WideBits.Aggregate

/-! # All grid blocks and tapes of the pruning routine -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary
variable {b r n h m g k : ℕ} {x : V} {a : Twin.Tree}

def cost (F : MM.Square) (r b m : ℕ) :=
  max (fee F.rule r b) (level (r*r) (b+b+m))

theorem groups (F : MM.Square) (hr : 0 < r) (hg : 0 < g)
    (z : Reduce.PassIn ℚ r n h (g*r)) (hd : Table rational (Matrix.of z.1.1) b)
    (hf : Table rational (Matrix.of z.1.2.1) b) :
    OK (cost F r b (g*r)) (tree (Reduce.groupsCode (K:=ℚ) (n:=n) (h:=h) F hr hg).program)
      ((pass r n h (g*r)).repr z) := by
  let U := fun i => Reduce.aggregate z.1 (z.2.1 i) z.2.2
  apply Feeds.use ((source (r*r) h).repr (K:=ℚ) U)
  · apply feed_table
    intro i
    let u : Reduce.Group ℚ r n (g*r) := (z.1,z.2.1 i,z.2.2)
    apply Feeds.seq ((group r n (g*r)).repr (K:=ℚ) u)
    · apply Feeds.plain
      · rfl
      · simplifyOut
        exact congrArg (fun v => Value.prod ((inputLink ℚ r n).repr (K:=ℚ) z.1)
          (.prod v ((mask (g*r)).repr z.2.2))) (read_at z.2.1 (ord n (g*r)) i)
    · exact ⟨(aggregate F hr hg u hf).safe.mono (le_max_left ..),(aggregate F hr hg u hf).eq⟩
  · exact (greedy U (summed z.1 z.2.1 z.2.2 hd hf)).mono (le_max_right ..)

theorem one_pass (F : MM.Square) (hr : 0 < r) (hg : 0 < g) (hh : 0 < h)
    (z : Reduce.PassIn ℚ r n h (g*r)) (hd : Table rational (Matrix.of z.1.1) b)
    (hf : Table rational (Matrix.of z.1.2.1) b) :
    OK (cost F r b (g*r)) (tree (Reduce.passCode (K:=ℚ) (n:=n) F hr hg hh).program)
      ((pass r n h (g*r)).repr z) := by
  exact seq (pair (free rfl) (groups F hr hg z hd hf)) (free rfl)

abbrev pruneIn (r n c h m l : ℕ) := Twin.pair (inputLink ℚ r n)
  (Twin.pair (vec (Fin c) (vec (Fin h) (ord n m))) (vec (Fin l) (mask m)))

theorem prune {c l : ℕ} (F : MM.Square) (hr : 0 < r) (hg : 0 < g) (hh : 0 < h)
    (z : Reduce.PruneIn ℚ r n c h (g*r) l) (hd : Table rational (Matrix.of z.1.1) b)
    (hf : Table rational (Matrix.of z.1.2.1) b) :
    OK (cost F r b (g*r)) (tree (Reduce.pruneCode (K:=ℚ) (n:=n) (b:=c) (l:=l) F hr hg hh).program)
      ((pruneIn r n c h (g*r) l).repr z) := by
  apply seq
  · apply table; intro i
    apply seq
    · apply table; intro j
      let u : Reduce.PassIn ℚ r n h (g*r) := (z.1,z.2.1 i,z.2.2 j)
      apply pipe ((pass r n h (g*r)).repr (K:=ℚ) u)
      · rfl
      · simplifyOut
        exact congrArg (Value.prod ((inputLink ℚ r n).repr (K:=ℚ) z.1))
          (congrArg₂ Value.prod (read_at z.2.1 (vec (Fin h) (ord n (g*r))) i)
            (read_at z.2.2 (mask (g*r)) j))
      · exact one_pass F hr hg hh u hd hf
    · exact free rfl
  · exact free rfl

end WLMI.WideBits
