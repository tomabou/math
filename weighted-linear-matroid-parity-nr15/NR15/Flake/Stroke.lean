import NR15.Flake.Mirror

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR53.Front NR15.Frost NR15.Ridge NR15.Mouth
variable {F : Type} [Field F] [DecidableEq F] {n u b t k l m d i j H N D : ℕ}
  {z z' w w' : Cabinet F} {v v' : Glass F} {s s' : Guide F} {p : Scale}
  {h h' : Pile F} {f : Mem Bool} {r : Bool} {α : Mem ℕ} {π : Mem ℤ} {A B : Grid F}
  {δ T : ℝ}


theorem Mirror.light (e : Mirror v v') (p : Scale) (t) : lead p v t = lead p v' t := by
  have l : name v = name v' := by funext d i;simp only [name,e.kept,e.tip,e.dims]
  have u : hot p v = hot p v' := by funext d a i;simp only [hot,e.kept,e.tip]
  have g : lamp p v = lamp p v' := by funext d;simp only [lamp,lamps,u,e.dims,l]
  simp only [lead,Mouth.lights,g]

theorem Mirror.index (e : Mirror v v') (u) : Compact.index v u = Compact.index v' u := by
  simp only [Compact.index,Compact.keep,e.kept]

def Match (s s' : Guide F) := Mirror s.1 s'.1 ∧ s.2 = s'.2

theorem Match.member (e : Match s s') : Mouth.member s = Mouth.member s' := by
  funext i d
  simp only [Mouth.member,e.1.kept,e.1.tip,e.2]

theorem Match.chart (e : Match s s') (x) :
    Mouth.chart s π A x = Mouth.chart s' π A x := by
  simp only [Mouth.chart,Mouth.point,Mouth.change,band,Mouth.quote,e.2,e.1.tip,e.1.val,e.member,e.1.save]

theorem Match.rows (e : Match s s') (r) : Rim.useRow r s = Rim.useRow r s' := by
  funext d i
  simp only [Rim.useRow,e.1.kept,e.member]

theorem Match.turn (e : Match s s') (r) : Rim.turn r s = Rim.turn r s' := by
  funext u b d A
  have l : Rim.rewriteCell r s = Rim.rewriteCell r s' := by
    funext d A i j
    simp only [Rim.rewriteCell,Rim.scalar,e.1.tip,e.1.val]
  have h : Rim.row r s = Rim.row r s' := by
    funext b d A i
    simp only [Rim.row,e.rows,l]
  simp only [Rim.turn,h]

theorem Match.allot (e : Match s s') : Rim.allot r s u b t = Rim.allot r s' u b t := by
  simp only [Rim.allot,Rim.turnFee,Rim.rowFee,e.rows]


end NR15.Flake
