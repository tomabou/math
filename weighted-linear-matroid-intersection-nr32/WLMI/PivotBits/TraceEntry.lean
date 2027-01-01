import WLMI.PivotBits.TraceBase

/-! # The actual pivot entry and both nested table commands -/
set_option Elab.async false

noncomputable section
namespace WLMI.PivotBits.TraceCheck
open WLMI.Twin WLMI.History WLMI.BodyHeight WLMI.Model
variable {k r n : ℕ} {x : V} {a b : Twin.Tree}

def Small (k : ℕ) (v : V) := magnitude v.scalar ≤ 2^k
def Cells (k : ℕ) (v : V) := ∀ i j, Small k ((v.read i).read j)

theorem inv (ha : plain a = true) (hx : Small k (out a x)) :
    OK k (.seq a (.atom .kinv)) x := by
  apply seq
  · exact free ha
  · apply atom
    rw [charge]
    exact hx

theorem times (ha : plain a = true) (hb : OK k b x) (hx : Small k (out a x)) :
    OK k (.seq (.pair a b) (.atom .kmul)) x := by
  apply seq
  · exact pair (free ha) hb
  rw [out_pair]
  apply atom
  rw [charge]
  exact min_le_of_left_le hx

theorem div (ha : plain a = true) (hb : plain b = true)
    (hx : Small k (out a x)) (hy : Small k (out b x)) :
    OK k (.seq (.pair a (.seq b (.atom .kinv))) (.atom .kmul)) x :=
  times (k:=k) (x:=x) (a:=a) (b:=.seq b (.atom .kinv)) ha (inv (k:=k) (x:=x) hb hy) hx

theorem cell {i j : Twin.Tree} {m n : ℕ} (h : Cells k (out a x)) :
    Small k (out (.seq (.pair (.seq (.pair a i) (.atom (.read m))) j) (.atom (.read n))) x) := by
  simp only [out_seq,out_pair,out_atom,Instruction.apply,Value.fst,Value.snd]
  exact h _ _

theorem entry (r n : ℕ) (hc : Cells k x.fst) :
    OK k (tree (Build.pivotEntry (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply branch
  · exact free rfl
  · apply div; rfl; rfl
    · apply cell; exact hc
    · apply cell; exact hc
  · apply seq
    · apply pair; exact free rfl
      apply times; rfl
      · apply div; rfl; rfl
        · apply cell; exact hc
        · apply cell; exact hc
      · apply cell; exact hc
    · exact free rfl

macro "simplifyOut" : tactic => `(tactic|
  simp only [Build.proj₁,Build.proj₂,Build.pair,Build.seq,Build.atom,tree,instruction,
    out_pair,out_seq,out_atom,Instruction.apply,Value.fst,Value.snd])
theorem pivot (r n : ℕ) (hc : Cells k x.fst) :
    OK k (tree (Build.pivotCode (K:=ℚ) (r:=r) (n:=n)).program) x := by
  apply table
  intro i
  apply table
  intro j
  apply seq; exact free rfl
  apply entry
  simplifyOut
  exact hc

end WLMI.PivotBits.TraceCheck
