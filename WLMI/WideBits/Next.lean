import WLMI.ProductBits.TraceWide

/-! # The cut-producing augmentation used to certify a restriction -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
variable {k r n b : ℕ} {x : V} {a c d : Twin.Tree}
variable {D F : Tab ℚ r n}

theorem either (hc : OK k c x)
    (ha : ∀ y, (out c x).out = .inl y → OK k a (.prod x y))
    (hd : ∀ y, (out c x).out = .inr y → OK k d (.prod x y)) :
    OK k (.sum c a d) x := by
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,List.mem_append] at he
  rcases he with he|he
  · exact hc e he
  split at he
  · rename_i y hy
    exact ha y hy e he
  · rename_i y hy
    exact hd y hy e he

theorem sum_free (ha : plain a = true) (hc : plain c = true) (hd : plain d = true) :
    plain (.sum a c d) = true := by
  rw [plain,ha,hc,hd]; rfl

theorem find_plain : plain (tree (Cert.findCode (K:=ℚ) (r:=r) (n:=n)).program) = true := by
  apply choose
  · apply timesLoop
    · rfl
    · apply cat
      · rfl
      · apply sum_free
        · exact TraceCheck.tick
        · rfl
        · rfl
  · rfl
  · rfl

theorem moving (z : Build.AugIn ℚ r n) (pl : WLMI.Plan r n) (hz : Solver.From D F z.2.1)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    OK (budget rational r b) (tree (Cert.moveToCode (K:=ℚ) (r:=r) (n:=n)).program)
       ((walkIn r n).repr (z,pl)) := by
  apply pair
  · apply opt
    · apply via (node r n).repr (tables r n).repr (WLMI.move pl.2.1)
        (fun u => Solver.From D F u.1) (fun u => (moveIn r n).repr (pl.2.1,u)) (z.2.1,pl.1) hz
      · intro u v hu he
        have hw := hu.move pl.2.1 u.2
        rw [show WLMI.move pl.2.1 (u.1,u.2) = _ from he] at hw
        exact hw
      · rfl
      · simplifyOut
        rfl
      · rfl
      · intro u
        simplifyOut
        rfl
      · intro u hu
        exact TraceCheck.move r n (TraceCheck.both hu hd hf)
      · intro u
        exact motion (pl.2.1,u)
    · exact free rfl
    · intro y _
      exact free rfl
  · exact free rfl

theorem further (z : Build.AugIn ℚ r n) (hz : Solver.From D F z.2.1)
    (hd : Table rational (Matrix.of D) b) (hf : Table rational (Matrix.of F) b) :
    OK (budget rational r b) (tree (Cert.nextCode (K:=ℚ) (r:=r) (n:=n)).program)
       ((augIn r n).repr z) := by
  apply either
  · exact seq (free rfl) (free find_plain)
  · intro y _
    exact free rfl
  · intro y hy
    have he := TraceCheck.repr (p:=Cert.findCode (K:=ℚ) (r:=r) (n:=n))
      (Twin.Proofs.WLMI.Cert.findCode (base (@Eq ℚ))) (z.2.1,z.1,z.2.2)
    simp only [Build.seq,tree,out_seq] at hy
    change (out (tree (Cert.findCode (K:=ℚ) (r:=r) (n:=n)).program) ((findIn r n).repr (z.2.1,z.1,z.2.2))).out = _ at hy
    simp only at he
    erw [he,asSum] at hy
    cases hh : Cert.find z.2.1 z.1 z.2.2 with
    | inl q => rw [hh] at hy; contradiction
    | inr pl =>
      rw [hh] at hy
      cases hy
      exact seq (moving z pl hz hd hf) (free rfl)

end WLMI.WideBits
