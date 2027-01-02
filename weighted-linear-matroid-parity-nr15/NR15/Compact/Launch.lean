import NR15.Compact.Active

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}

variable {p : Mouth.Scale} {a a₀ a₁ : Ridge.Deck F n} {π : Fin n → ℤ} {χ : Fin n → Bool}
  {h : Fin n} {m : Fin n → ℕ} {w z : Mouth.Glass F} {f : Mem ℤ}
  {L : List (Ridge.Stroke F n)} {G : Matrix (Fin n) (Fin n) F} {X : ℕ → Fin n → F}


def rows (x : Rim.Job F) := index x.2.1.2 x.1.1.1
def send (x : Rim.Job F) := output (rows x) (Mouth.draw (Rim.canvas x))

def bill (δ : ℝ) (n u b t H N D V K : ℕ) :=
  (Mouth.loopBill n t : ℝ) + Rim.loose u b t V + area u t + shortPrice δ K b t H N 4 D

structure Ready (δ : ℝ) (v : Rim.Job F) (N D : ℕ) (B : ℝ) : Prop where
  lead : (Mouth.loopBill v.2.1.2.1.1 v.1.2.1:ℝ) ≤ B
  down : (Rim.allot false (Rim.left v).2.1 v.1.1.1 v.1.1.2 v.1.2.1:ℝ) ≤ B
  up : (Rim.allot true (Rim.right v).2.1 v.1.1.1 v.1.1.2 v.1.2.1:ℝ) ≤ B
  draw : Shear.Fits (Mouth.draw (Rim.canvas v)) N 4 D
  closed : Closed (rows v) (Mouth.draw (Rim.canvas v))
  box : area v.1.1.1 v.1.2.1 ≤ B
  time : shortPrice δ (count (rows v)) v.1.1.2 v.1.2.1 v.1.2.2 N 4 D ≤ B

theorem Ready.mono {v : Rim.Job F} {B B' : ℝ} (y : Ready δ v N D B)
    (z : B ≤ B') : Ready δ v N D B' :=
  ⟨y.lead.trans z,y.down.trans z,y.up.trans z,y.draw,y.closed,y.box.trans z,y.time.trans z⟩

theorem ok (y : Rim.Passage p a₀ a₁ χ π L G z w f u b t H N D)
    (A : Grid F) : Closed (index w u)
      (Mouth.draw (Rim.canvas (Rim.task p z w f A u b t H))) := by
  obtain ⟨h,e⟩ := y.view
  exact accepted (x:=Mouth.draw (Rim.canvas (Rim.task p z w f A u b t H))) y.upper y.pos
    (e.marks y.price y.pos y.rows y.shade (Rim.lifted (Rim.right
      (Rim.task p z w f A u b t H))) b H)

open Matrix

theorem success (y : Rim.Passage p a₀ a₁ χ π L G z w f u b t H N D)
    (e : Mouth.Lists A u b X) :
    Mouth.Lists (send (Rim.task p z w f A u b t H)) u b (fun l => G *ᵥ X l) := by
  intro i r j k
  exact ((ok y A).result (y.cleared 1 A).draw r k).trans (y.success A X e i r j k)


end NR15.Compact
