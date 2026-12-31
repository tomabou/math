import Rank2.UniformExtension.Panels

/-! Each scalar instruction has a fully emitted finite program. Even
table reads are literal ordinals; branching in division is implemented
via the rank of a computed matrix. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

open UniformMM UniformMM.Emission UniformElim
variable {n : ℕ}

abbrev Block (n : ℕ) := Grid n n
abbrev Two (n : ℕ) := Shape.pair (Block n) (Block n)
abbrev Triple (n : ℕ) := Shape.pair (Block n) (Two n)
abbrev Outcome (n : ℕ) := Shape.pair (Block n) (.pair .flag (Block n))

namespace Panels

def bit {A : Shape} (b : Bool) : Emit A .num :=
  if b then one else zero

def numeral {A : Shape} (n : ℕ) (b : Bool) : Emit A (Block n) :=
  Emission.matrix (fun i j => (bit (b && decide (i = j))).charge 4)

def addition (n : ℕ) : Emit (Two n) (Block n) :=
  Emission.matrix (fun i j => op .add (fst.get i j) (snd.get i j))

def plain (p : Emit (Two n) (Block n)) : Emit (Triple n) (Two n) :=
  pair fst (seq snd p)

variable (q : Panels n)

def test : Emit (Block n) .flag := le (q.inv.seq fst) (number 0)

def ae : Emit (Two n) (Block n) := call q.mul snd fst

def ep : Emit (Two n) (Block n) := call q.mul fst (q.ae.seq (q.inv.seq snd))

def delta : Emit (Two n) (Block n) := call diff fst (call q.mul q.ep q.ae)

def splitCode : Emit (Two n) (Outcome n) :=
  Emission.cond (q.delta.seq q.test)
    (pair fst (pair (flag false) q.ep))
    (pair q.delta (pair (flag true) (numeral n false)))

def probe : Emit (Two n) (.pair (Block n) .flag) :=
  q.splitCode.seq (pair fst (snd.seq fst))

def quotient : Emit (Triple n) (Two n) :=
  keep (seq (pair fst (snd.seq snd)) q.splitCode)
    (pair (snd.seq fst)
      (call q.mul (fst.seq (snd.seq fst)) (snd.seq (snd.seq snd))))

def bin : Arith → Emit (Triple n) (Two n)
  | .add => plain (addition n)
  | .sub => plain diff
  | .mul => plain q.mul
  | .div => q.quotient

theorem bit_code {A : Shape} (b : Bool) :
    (bit b : Emit A _).code = Code.lit b := by cases b <;> rfl

theorem numeral_code {A : Shape} (b : Bool) :
    (numeral n b : Emit A _).code = Extension.numeral (Fin n) b := by
  simp only [numeral,code_matrix,code_charge,bit_code,Extension.numeral]

theorem addition_code :
    (addition n).code = Extension.plusM (Fin n) := by
  simp only [addition,code_matrix,code_op,code_get,code_fst,code_snd,Extension.plusM,Code.add]

theorem ae_code : q.ae.code = q.code.ae := rfl

theorem ep_code : q.ep.code = q.code.ep := rfl

theorem delta_code : q.delta.code = q.code.delta := by
  simp only [delta,code_call,code_diff,code_fst,ep_code,ae_code,Extension.Kernels.delta]
  rfl

theorem split_code : q.splitCode.code = q.code.splitCode := by
  simp only [splitCode,code_cond,code_seq,delta_code,code_pair,code_flag,numeral_code,
    code_fst,ep_code,Extension.Kernels.splitCode]
  rfl

theorem probe_code : q.probe.code = q.code.probe := by
  simp only [probe,code_seq,split_code,code_pair,code_fst,code_snd,Extension.Kernels.probe]

theorem quotient_code : q.quotient.code = q.code.quotient := by
  simp only [quotient,code_keep,code_seq,code_pair,code_snd,code_fst,
    split_code,code_call,Extension.Kernels.quotient]
  rfl

theorem bin_code (o : Arith) : (q.bin o).code = q.code.bin o := by
  cases o with
  | add => simp only [bin,plain,code_pair,code_fst,code_seq,code_snd,addition_code]; rfl
  | sub => simp only [bin,plain,code_pair,code_fst,code_seq,code_snd,code_diff]; rfl
  | mul => rfl
  | div => exact q.quotient_code

def gates : Extension.Kit (Fin n) :=
  ⟨fun b => (numeral n b : Emit (Block n) _).code,
   fun o => (q.bin o).code,q.probe.code⟩

theorem gates_eq : q.gates = q.code.mkKit := by
  simp only [gates,numeral_code,bin_code,probe_code,Extension.Kernels.mkKit]

end Panels
end Rank2.UniformExtension
