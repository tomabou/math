import Rank2.UniformExtension.Launch
import Rank2.UniformExtension.Verified

/-! Ground input arrays for the direct interpreter. Each scalar is
copied to the diagonal of its block. The other cells are explicit zeros. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM
open UniformMM.Emission
variable {n a : ℕ} {K : Type} [Field K] [DecidableEq K]

abbrev VectorIn (a : ℕ) := Rank2.UniformExtension.Input a
abbrev Loaded (a n : ℕ) := Shape.pair (Block n) (Symbols a n)

def copy (n a : ℕ) (r : Fin a) : Emit (VectorIn a) (Block n) :=
  Emission.matrix fun i j =>
    if i = j then (arg.fetch r).charge 2 else zero.charge 2

def seed (n a : ℕ) : Emit (VectorIn a) (Loaded a n) :=
  pair (Panels.numeral n true) (Emission.tab (copy n a))

theorem copy_code (r : Fin a) :
    (copy n a r).code = Extension.ground (Fin n) (.atIdx .arg r) := by
  simp only [copy,code_matrix,Extension.ground]
  congr 1
  funext i j
  split <;> rfl

theorem seed_time (hn : 0 < n) :
    (seed n a).work ≤ 27*(n*n) + a * (27*(n*n)+5) + 4 := by
  have h (i : Fin a) : (copy n a i).work ≤ 27*(n*n) := by
    apply UniformElim.grid_work hn le_rfl le_rfl
    intro i j
    split
    · exact (by decide : 3+2 ≤ 11)
    · exact (by decide : 1+2 ≤ 11)
  have ht := tab_work h
  have hh := Panels.numeral_work (A:=VectorIn a) hn true
  simp only [seed,pair]
  omega

def seedCost (n a : ℕ) :=
  Extension.cellW n + a * (Extension.cellW n+2)

theorem seed_eval (n : ℕ) (x : Fin a → K) :
    Extension.Eval (seed n a).code x ((1 : Sq n K),fun i => Matrix.scalar (Fin n) (x i))
      (seedCost n a) := by
  have h : Extension.Eval (Extension.numeral (Fin n) true : Code (Point a) _)
      x (1 : Sq n K) (Extension.cellW n) := by
    conv_rhs => rw [← Fintype.card_fin n]
    unfold Extension.cellW Code.matCost
    apply Extension.Eval.table
    intro i
    apply Extension.Eval.table
    intro j
    simp [Extension.Eval,Extension.exec,Code.run,Run.step,Matrix.one_apply]
  have h' (i : Fin a) : Extension.Eval (copy n a i).code x
      (Matrix.scalar (Fin n) (x i)) (Extension.cellW n) := by
    rw [copy_code]
    conv_rhs => rw [← Fintype.card_fin n]
    exact Extension.ground_eval ⟨rfl,by exact (by decide : 2 ≤ 4)⟩
  have hh := h.pair (Extension.Eval.table h')
  rw [Fintype.card_fin] at hh
  rw [seed,code_pair,code_tab,Panels.numeral_code]
  exact hh

def primeInput (n : ℕ) (x : Vector K a) : Meter (State n K × Cells a n K) :=
  let t := seed n a
  let r := t.tape.exec (fun _ => 0) x
  ⟨r.val,64*t.work+r.work+16⟩

def initTime (n a : ℕ) :=
  64*(27*(n*n)+a*(27*(n*n)+5)+4)+seedCost n a+16

theorem initialized (hn : 0 < n) (x : Vector K a) :
    let r := primeInput n x
    graph r.val.1 = 1 ∧ (∀ i, graph (r.val.2.get i) = Matrix.scalar (Fin n) (x.get i)) ∧
    r.work ≤ initTime n a := by
  have hh := Tape.agrees (fun _ => 0) (seed n a).tape x
  have he := seed_eval n x.get
  have hv : (graph (primeInput n x).val.1,fun i => graph ((primeInput n x).val.2.get i)) =
      ((1 : Sq n K),fun i => Matrix.scalar (Fin n) (x.get i)) := hh.1.trans he.1
  refine ⟨congrArg Prod.fst hv,fun i => congrFun (congrArg Prod.snd hv) i,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (seed_time hn))
    (hh.2.1.le.trans he.2)) _

end Rank2.UniformExtension.Virtual
