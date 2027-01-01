import FastLDMI.Audit.LiveMM.Entry
import FastLDMI.Audit.MatrixLoops.Compact

/-! Compaction by countdowns, then rectangular products and one elimination. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def pipeline (z : F → Bool) (s : Seed) (d : Bank) {A B : Type} :
    Pipeline F A B → A → Result B
  | .basic p,x => operate z s p.code x
  | .solve,x =>
    let y := eliminate z s x
    ⟨y.value,1+y.cost⟩
  | @Pipeline.product _ _ _ L _ _ _ _ _ _,x =>
    let y := bank d (L+1) x.1 x.2
    ⟨Matrix.of y.value,1+1+1+y.cost⟩
  | .pair u v,x =>
    let y := pipeline z s d u x
    let w := pipeline z s d v x
    ⟨(y.value,w.value),y.cost+w.cost+2⟩
  | .pipe u v,x =>
    let y := pipeline z s d u x
    let w := pipeline z s d v y.value
    ⟨w.value,y.cost+w.cost+1⟩

theorem pipeline_eq (hz : ∀ a, z a = true ↔ a = 0)
    (s : Seed) (d : Bank) (p : Pipeline F A B) (x : A) :
    pipeline z s d p x = MatrixLoops.pipeline z s d p x := by
  induction p with
  | basic p => exact operate_eq z s p.code x
  | solve =>
    simp only [pipeline,eliminate_exact hz,MatrixLoops.pipeline,MatrixLoops.eliminate_exact hz]
  | product => simp only [pipeline,bank_exact,MatrixLoops.pipeline,MatrixLoops.bank_exact]
  | pair u v hu hv => simp only [pipeline,hu,hv,MatrixLoops.pipeline]
  | pipe u v hu hv => simp only [pipeline,hu,hv,MatrixLoops.pipeline]

def compressed (z : F → Bool) (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    Result (Bool × Sq F m) :=
  let a := MatrixLoops.select b
  have h : a.value.size ≤ m := by
    dsimp only [a]
    rw [MatrixLoops.select_exact]
    exact (compact_chosen b).le
  let y := pipeline z s d (selected h) (x,a.value.index)
  ⟨y.value,a.cost+1+2+2+1+y.cost⟩

theorem compressed_exact (hz : ∀ a, z a = true ↔ a = 0) (s : Seed)
    (d : Bank) (b : Flags m) (x : Sq F m) :
    compressed z s d b x = Schur.compressed s d b x := by
  rw [← MatrixLoops.compressed_exact hz]
  simp only [compressed,pipeline_eq hz,MatrixLoops.pivot]

end FastLDMI.Audit.LiveMM
