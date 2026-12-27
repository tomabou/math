import WLMI.WideBits.Groups
import WLMI.WideBits.Sort

/-! # All instructions of an arbitrary attempt -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary
variable {b r n h m g k : ℕ} {x : V} {a : Twin.Tree}
variable {c l t : ℕ}

abbrev tr (r n l m : ℕ) := Twin.pair (inputLink ℚ r n) (vec (Fin l) (mask m))

theorem restrict (F : MM.Square) (hr : 0 < r) (hg : 0 < g) (hh : 0 < h)
    (c : ℕ) (A : Reduce.Sort.Routine ℚ n (h*(g*r)) t) (d : Fin n)
    (ea : Twin.Records.WLMI.Reduce.Sort.Routine (base (@Eq ℚ)) A A)
    (ha : plain (tree A.code.program) = true)
    (z : Reduce.TrIn ℚ r n l (g*r)) (hd : Table rational (Matrix.of z.1.1) b)
    (hf : Table rational (Matrix.of z.1.2.1) b) :
    Feeds (cost F r b (g*r))
      (tree (Reduce.restrictRandomCode (l:=l) F hr hg hh c A d).program)
      ((tr r n l (g*r)).repr z)
      ((request n r (Reduce.retained c l r (g*r))).repr
        (Reduce.restrictRandom hh c A d z,z.1)) := by
  refine ⟨?_,TraceCheck.repr (p:=Reduce.restrictRandomCode F hr hg hh c A d)
    (Twin.Proofs.WLMI.Reduce.restrictRandomCode (base (@Eq ℚ)) F hr hg hh c A A ea d) z⟩
  let y : Reduce.PruneIn ℚ r n c h (g*r) l := (z.1,Reduce.layout A d c z.1.2.2,z.2)
  apply pair
  · apply Feeds.use ((pruneIn r n c h (g*r) l).repr (K:=ℚ) y)
    · apply Feeds.pair
      · exact Feeds.plain rfl rfl
      · apply Feeds.pair
        · apply Feeds.seq ((weight n).repr (K:=ℚ) z.1.2.2)
          · apply Feeds.plain
            · rfl
            · simplifyOut
              rfl
          · exact Feeds.plain (layout A d c ha)
              (TraceCheck.repr (p:=Reduce.layoutCode A d c)
                (Twin.Proofs.WLMI.Reduce.layoutCode (base (@Eq ℚ)) A A ea d c) z.1.2.2)
        · exact Feeds.plain rfl rfl
    · exact prune F hr hg hh y hd hf
  · exact free rfl

def total (F : MM.Square) (r b m : ℕ) := max (cost F r b m) (audit F r b)

theorem attempt (F : MM.Square) (hr : 0 < r) (hn : r ≤ n) (hg : 0 < g) (hh : 0 < h)
    (hs : r ≤ Reduce.retained c l r (g*r)) (A : Reduce.Sort.Routine ℚ n (h*(g*r)) t) (d : Fin n)
    (ea : Twin.Records.WLMI.Reduce.Sort.Routine (base (@Eq ℚ)) A A)
    (ha : plain (tree A.code.program) = true)
    (z : Reduce.TrIn ℚ r n l (g*r)) (hd : Table rational (Matrix.of z.1.1) b)
    (hf : Table rational (Matrix.of z.1.2.1) b) :
    OK (total F r b (g*r)) (tree (Reduce.attemptCode F hr hn hg hh hs A d).program)
      ((tr r n l (g*r)).repr z) := by
  have he := restrict F hr hg hh c A d ea ha z hd hf
  exact Feeds.use _ ⟨he.safe.mono (le_max_left ..),he.eq⟩
    ((certify F hr hn hs (Reduce.restrictRandom hh c A d z,z.1) hd hf).mono (le_max_right ..))

end WLMI.WideBits
