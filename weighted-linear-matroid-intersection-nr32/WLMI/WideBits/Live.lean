import WLMI.ProductBits.TraceWide
import WLMI.PivotBits.Applications

/-! # Every arithmetic operation of the masked elimination step -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.ProductBits.Ordinary (Feeds handle)
variable {b h d k : ℕ} {x : V} {a : Twin.Tree}

def Row (k : ℕ) (v : V) : Prop := ∀ i, Small k (v.read i)

theorem reading {i : Twin.Tree} {m : ℕ} (h : Row k (out a x)) :
    Small k (out (.seq (.pair a i) (.atom (.read m))) x) := by
  simp only [out_seq,out_pair,out_atom,Twin.Instruction.apply,Value.fst,Value.snd]
  exact h _

theorem live (d h : ℕ) (hp : Cells k x.fst.fst.fst.fst) (hu : Row k x.fst.snd) :
    OK k (tree (Reduce.Elim.liveCode (K:=ℚ) (d:=d) (h:=h)).program) x := by
  apply pair
  · apply table; intro j
    apply table; intro l
    apply seq
    · apply pair; exact free rfl
      apply times_right
      · apply TraceCheck.div; rfl; rfl
        · apply reading; simplifyOut; exact hu
        · apply reading; simplifyOut; exact hu
      · exact free rfl
      · apply cell; simplifyOut; exact hp
    · exact free rfl
  · apply free
    apply rep_plain <;> rfl

theorem insert (d h : ℕ) (hp : Cells k x.fst.fst.fst) (hu : Row k x.snd) :
    OK k (tree (Reduce.Elim.insertCode (K:=ℚ) (d:=d) (h:=h)).program) x := by
  apply opt
  · exact free rfl
  · exact free rfl
  · intro y _
    exact live d h hp hu

theorem action (d : ℕ) (hp : Cells k x.fst) :
    OK k (tree (Reduce.Elim.actCode (K:=ℚ) (d:=d)).program) x := by
  apply table; intro i
  apply sigma; intro j
  apply times
  · rfl
  · exact free rfl
  · apply cell; simplifyOut; exact hp

abbrev vector (d : ℕ) := vec (Fin d) (base (@Eq ℚ))
abbrev source (d h : ℕ) := vec (Fin h) (vector d)
abbrev state (d h : ℕ) := Twin.pair (tableOf d d) (lab d h)
abbrev turn (d h : ℕ) := Twin.pair (source d h) (Twin.pair (same (A:=Fin h)) (state d h))

theorem encoded_row {A : Matrix (Fin d) (Fin h) ℚ} (ha : Table rational A k) (i : Fin h) :
    Row k ((vector d).repr (K:=ℚ) (fun j => A j i)) := by
  let M : Tab ℚ 1 d := fun _ j => A j i
  have hh : Table rational (Matrix.of M) k := (ha.select (fun _ : Fin 1 => i)).transpose
  intro j
  exact encoded hh 0 j

end WLMI.WideBits
