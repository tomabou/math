import WLMI.WideBits.Generate

/-! # Expanding any proposed certificate against the original matrices -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary
open WLMI.Reduce (Size)
variable {r n b s : ℕ}

abbrev list (s n : ℕ) : Link (Fin s → Fin n) (Fin s → Fin n) := vec (Fin s) same
abbrev request (n r s : ℕ) := Twin.pair (list s n) (inputLink ℚ r n)
abbrev proposal (n r s : ℕ) := Twin.pair (request n r s) (data r (Size r s))
abbrev entry (n r s : ℕ) := Twin.pair (list s n) (Twin.pair (tableOf r n)
  (Twin.pair (tableOf r (Size r s)) (lab r (Size r s))))

theorem dictionary {idx : Fin r → Fin (Size r s)} (p : Build ℚ idx 6)
    (ep : Twin.Program (base (@Eq ℚ)) same same p.program p.program)
    (ph : plain (tree p.program) = true)
    (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (z : Reduce.InSide ℚ n r s) (hz : Table rational (Matrix.of z.2.1) b) :
    OK (fee F.rule r b) (tree (Reduce.dictionary (n:=n) p F hr hn).program)
      ((entry n r s).repr z) := by
  apply pair
  · apply Feeds.use (inputs (Reduce.rows idx z.2.2.1) z.2.1)
    · apply Feeds.pair
      · apply Feeds.seq (handle z.2.2.1)
        · apply Feeds.plain
          · rfl
          · simplifyOut
            rfl
        · apply Feeds.plain
          · change (true && (true && plain (tree p.program)) && true) = true
            rw [ph]; rfl
          · exact TraceCheck.repr (p:=Reduce.rowsCode p)
              (Twin.Proofs.WLMI.Reduce.rowsCode (base (@Eq ℚ)) p p ep) z.2.2.1
      · apply Feeds.plain
        · rfl
        · simplifyOut
          rfl
    · exact wide F hr hn (.inr hz)
  · exact free rfl

theorem expand (F : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (z : Reduce.Widen ℚ n r s) (hd : Table rational (Matrix.of z.1.2.1) b)
    (hf : Table rational (Matrix.of z.1.2.2.1) b) :
    OK (fee F.rule r b) (tree (Reduce.expandCode (K:=ℚ) (s:=s) F hr hn).program)
      ((proposal n r s).repr z) := by
  apply pair
  · apply pair
    · apply pair
      · apply pair
        · apply pipe ((entry n r s).repr (K:=ℚ) (z.1.1,z.1.2.1,z.2.1.1.1.1))
          · rfl
          · simplifyOut
            rfl
          · exact dictionary (Reduce.leftCode s) (Twin.Proofs.WLMI.Reduce.leftCode
              (base (@Eq ℚ)) s) rfl F hr hn (z.1.1,z.1.2.1,z.2.1.1.1.1) hd
        · apply pipe ((entry n r s).repr (K:=ℚ) (z.1.1,z.1.2.2.1,z.2.1.1.1.2))
          · rfl
          · simplifyOut
            rfl
          · exact dictionary (Reduce.rightCode s) (Twin.Proofs.WLMI.Reduce.rightCode
              (base (@Eq ℚ)) s) rfl F hr hn (z.1.1,z.1.2.2.1,z.2.1.1.1.2) hf
      · exact free rfl
    · apply pair
      · apply pair
        · apply pair
          · apply pipe ((entry n r s).repr (K:=ℚ) (z.1.1,z.1.2.1,z.2.1.2.1.1.1))
            · rfl
            · simplifyOut
              rfl
            · exact dictionary (Reduce.leftCode s) (Twin.Proofs.WLMI.Reduce.leftCode
                (base (@Eq ℚ)) s) rfl F hr hn (z.1.1,z.1.2.1,z.2.1.2.1.1.1) hd
          · apply pipe ((entry n r s).repr (K:=ℚ) (z.1.1,z.1.2.2.1,z.2.1.2.1.1.2))
            · rfl
            · simplifyOut
              rfl
            · exact dictionary (Reduce.rightCode s) (Twin.Proofs.WLMI.Reduce.rightCode
                (base (@Eq ℚ)) s) rfl F hr hn (z.1.1,z.1.2.2.1,z.2.1.2.1.1.2) hf
        · exact free rfl
      · exact free rfl
  · exact free rfl

end WLMI.WideBits
