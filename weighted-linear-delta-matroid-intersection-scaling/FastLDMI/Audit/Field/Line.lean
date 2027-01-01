import FastLDMI.Audit.Field.Launch
import FastLDMI.MM.Compressed

/-! The principal block solver calls elimination at the actual size of
the compact list. The product's positive cap is computed by a successor. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F] {z : F → Bool} {D : ℕ → Prop}

def line (D : ℕ → Prop) {A B : Type} : Pipeline F A B → Prop
  | .basic p => ready D p
  | @Pipeline.solve _ _ _ k => D k
  | @Pipeline.product _ _ _ L m n k _ _ _ => D L ∧ D m ∧ D n ∧ D k
  | .pair u v | .pipe u v => line D u ∧ line D v

def steps (z : F → Bool) (s : Seed) (d : Bank) {A B : Type} :
    Pipeline F A B → A → Result B
  | .basic p,x => execute z s p.code x
  | .solve,x =>
    let y := launchZero z s report x
    ⟨y.value,1+y.cost⟩
  | @Pipeline.product _ _ _ L _ _ _ _ _ _,x =>
    let y := d.run (L+1) x.1 x.2
    ⟨Matrix.of y.value,1+1+1+y.cost⟩
  | .pair u v,x =>
    let y := steps z s d u x
    let w := steps z s d v x
    ⟨(y.value,w.value),y.cost+w.cost+2⟩
  | .pipe u v,x =>
    let y := steps z s d u x
    let w := steps z s d v y.value
    ⟨w.value,y.cost+w.cost+1⟩

theorem steps_exact (u : ∀ x, z x = true ↔ x = 0) (s : Seed) (d : Bank)
    {p : Pipeline F A B} (a : line D p) (x : A) : steps z s d p x = p.run s d x := by
  induction p with
  | basic p => exact execute_exact u s (p := p) a x
  | solve => simp only [steps,Pipeline.run,eliminate_exact u]
  | product => rfl
  | pair p q hp hq =>
    obtain ⟨b,c⟩ := a
    simp only [steps,Pipeline.run,hp b,hq c]
  | pipe p q hp hq =>
    obtain ⟨b,c⟩ := a
    simp only [steps,Pipeline.run,hp b,hq c]

end FastLDMI.Audit.FieldCheck
