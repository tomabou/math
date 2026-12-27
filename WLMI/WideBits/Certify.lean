import WLMI.WideBits.Expand

/-! # The complete nonlinear trace of checking a proposed restriction -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary
open WLMI.Reduce (Size)
variable {r n b s : ℕ}

theorem side {D : Tab ℚ r n} (h : Table rational (Matrix.of D) b)
    (f : Fin s → Fin n) (u : Fin r → Fin (Size r s)) :
    Table rational (Matrix.of (Reduce.side f u D)) b := by
  obtain ⟨d,hd,hb,hm⟩ := h
  refine ⟨d,hd,hb,fun i j => ?_⟩
  simp only [Matrix.of_apply,Reduce.side]
  cases Reduce.name f j with
  | some e => exact hm i e
  | none =>
    simp only [Option.map_none,Option.getD_none]
    split
    · rwa [mul_one]
    · rw [mul_zero]
      exact rational.zero _

def audit (F : MM.Square) (r b : ℕ) := max (budget rational r b) (fee F.rule r b)

theorem verdict_plain :
    plain (tree (Reduce.verdictCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by rfl

theorem certify (F : MM.Square) (hr : 0 < r) (hn : r ≤ n) (hs : r ≤ s)
    (z : Reduce.Request ℚ n r s) (hd : Table rational (Matrix.of z.2.1) b)
    (hf : Table rational (Matrix.of z.2.2.1) b) :
    OK (audit F r b) (tree (Reduce.certifyCode (K:=ℚ) F hr hn hs).program)
      ((request n r s).repr z) := by
  let p := Reduce.restrict z.1 z.2
  let a := Cert.generate p
  apply seq
  · apply pair
    · exact free rfl
    · apply Feeds.use ((proposal n r s).repr (K:=ℚ) (z,a))
      · apply Feeds.pair
        · exact Feeds.plain rfl rfl
        · apply Feeds.seq ((inputLink ℚ r (Size r s)).repr p)
          · exact Feeds.plain rfl (TraceCheck.repr (p:=Reduce.restrictCode)
              (Twin.Proofs.WLMI.Reduce.restrictCode (base (@Eq ℚ))) z)
          · exact ⟨(generate p (side hd z.1 _) (side hf z.1 _)).mono (le_max_left ..),
              TraceCheck.repr (p:=Cert.generateCode)
                (Twin.Proofs.WLMI.Cert.generateCode (base (@Eq ℚ))) p⟩
      · exact (expand F hr hn (z,a) hd hf).mono (le_max_right ..)
  · exact free verdict_plain

end WLMI.WideBits
