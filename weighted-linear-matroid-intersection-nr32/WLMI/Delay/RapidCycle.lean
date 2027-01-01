import WLMI.Delay.RapidOpen
import WLMI.Delay.RapidClose

/-! # Joining the two searches and carrying the credit for deferred products -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
variable (J : Kit K r n N h k l) {z : Desk K r n}
  {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)
variable (M : MM.Shapes)

def cycleRun : Cmd K (Input K r n N l) (Desk K r n) :=
  .seq (.pair (.atom .fst) (beginCode J)) (closeCode J M)

def cycleFee (n r h l k : ℕ) := 2+beginFee n r h l k+closeFee n r h l
def cycleRisk (n r N : ℕ) := beginRisk n r N+Sparse.badCount r n

theorem cycle_ok (hz : Sparse.Honest z.1.1) (ho : Ordered D F w z.cfg)
    (hw : Grid w) (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect z.1.pair) :
    ∃ v : Desk K r n, Sparse.Honest v.1.1 ∧ cycle H w z.cfg = v.cfg ∧
    Likely (fun b : Bits N l =>
      let out := (cycleRun J M).run ((w,b),z)
      out.1 = v ∧ out.2 + Sparse.reserve M h l v.1.1 ≤ cycleFee n r h l k+
        changes H w z.cfg*Sparse.moveRate M h l n r+
          Sparse.reserve M h l z.1.1) (cycleRisk n r N) := by
  let y := deskOpen H w z
  have h₀ : Sparse.Honest y.1.1 := hz
  have h₁ := begin_ok J H hz ho hc hr hf
  obtain ⟨v,hv,he,hh⟩ := close_ok J M h₀ (opening H ho hw hc hr hf)
  refine ⟨v,hv,he,?_⟩
  apply (h₁.and hh).map
  rintro b ⟨⟨ha,hb⟩,⟨hu,ht⟩⟩
  simp only [cycleRun,Cmd.run,Atom.ticks,addCost,ha]
  refine ⟨hu,?_⟩
  have aux (a b c d t e f : ℕ) (ha : a ≤ e) (hb : b+c ≤ f+t+d) :
      1+a+1+b+c ≤ 2+e+f+t+d := by omega
  exact aux _ _ _ _ _ _ _ hb ht

def testFee (r n : ℕ) := 50+n*(60+r*300)
def testCode : Build K (fun a : Input K r n N l => decide (defect a.2.1.pair = 0))
    (testFee r n) := by
  apply Build.limit
  · exact (atom .snd).proj₁.proj₂.proj₁.proj₁.proj₁.seq defectTest
  · unfold testFee; omega

def step : Cmd K (Input K r n N l) (Desk K r n ⊕ Desk K r n) :=
  .branch testCode.program (.seq (.atom .snd) (.atom .right))
    (.seq (cycleRun J M) (.atom .left))

def stepFee (n r h l k : ℕ) := testFee r n+10+cycleFee n r h l k

theorem stop (b : Bits N l) (hf : defect z.1.pair = 0) :
    let out := (step J M).run ((w,b),z)
    out.1 = Sum.inr z ∧ out.2+3 ≤ stepFee n r h l k := by
  obtain ⟨ha,hb⟩ := testCode.spec (((w,b),z) : Input K r n N l)
  simp only [step,Cmd.run,ha,hf,decide_true,ite_true,addCost,Atom.ticks]
  exact ⟨trivial,by unfold stepFee; omega⟩

theorem advance (hz : Sparse.Honest z.1.1) (ho : Ordered D F w z.cfg)
    (hw : Grid w) (hc : Common D F R) (hr : R.card = r) (hf : 0 < defect z.1.pair) :
    ∃ v : Desk K r n, Sparse.Honest v.1.1 ∧ cycle H w z.cfg = v.cfg ∧
    Likely (fun b : Bits N l =>
      let out := (step J M).run ((w,b),z)
      out.1 = Sum.inl v ∧ out.2 + 3 + Sparse.reserve M h l v.1.1 ≤ stepFee n r h l k+
        changes H w z.cfg*Sparse.moveRate M h l n r+
          Sparse.reserve M h l z.1.1) (cycleRisk n r N) := by
  obtain ⟨v,hv,he,hh⟩ := cycle_ok J H M hz ho hw hc hr hf
  refine ⟨v,hv,he,hh.map ?_⟩
  rintro b ⟨hu,ht⟩
  obtain ⟨ha,hb⟩ := testCode.spec (((w,b),z) : Input K r n N l)
  simp only [step,Cmd.run,ha,hf.ne',decide_false,Bool.false_eq_true,ite_false,addCost,Atom.ticks,hu]
  exact ⟨trivial,by unfold stepFee; omega⟩

end WLMI.Rapid
