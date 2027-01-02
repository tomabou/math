import NR15.Back.Jobs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}
variable {b₀ b₁ b₂ : State F X} {j₀ j₁ : Job F} {l₀ l₁ l₂ : List (Job F)}
  {book : List (Frame F)} {fr : Frame F} {hot₀ : Shape F} {w₀ : Word F X} {π : Queue F}
  {tariff : Rate (State F X)}

open Stack (put)
open Request

def scanData (z : Word F X) : Scan F X := (((st z).1,index (st z)),req z)
def ahead (s : State F X) (x : Request F) (k : ℕ) :=
  kid x (s.1.old k) (s.1.initial k)

def plan (s : State F X) (x : Request F) (w : ℕ × ℕ × ℕ) (l : Queue F) (d : ℕ) :=
  let q := dest x
  if w.1 = 0 then
    output s (put (testPair (s.1.target (source x)) q) l) d (blank F)
  else
    let i := w.2.1
    let k := w.2.2
    let t := put (back F) (put (back F) (put (walk (capBy x (w.1-1))) l))
    let m := if active (index s) k then put (testPair (anchor (index s) k) q) t
      else put (walk (ahead s x k)) (put (bindAt (s.1.old k) q) t)
    output s (put (post (WP.push (pairAct F i))) m) d (WP.push (Atlas.take F i))

def step (v : Sensor F X) (z : Word F X) :=
  let w := Scan.search v (scanData z)
  let u := Scan.charge v (scanData z)
  plan (st z) (req z) w (rest z) (u/(st z).1.amt)

def toll (v : Sensor F X) (z : Word F X) :=
  Scan.charge v (scanData z) * (Scan.cost v (scanData z)+1)

theorem quick_ship : Quick F (fun z : Word F X => (st z).1.tall) ship := by
  unfold ship send publish Heap.join Heap.label;quick

theorem quick_step (v : Sensor F X) : Quick F (toll v) (step v) := by
  let g (z : Word F X × ℕ × ℕ × ℕ) :=
    plan (st z.1) (req z.1) z.2 (rest z.1)
      ((Scan.limit (scanData z.1) - z.2.1 + 1)/(st z.1).1.amt)
  exact (Scan.quick_search v).use
    (show Fixed F (scanData (F:=F) (X:=X)) by circuit)
    (show Fixed F g by unfold g plan;dsimp only;circuit)

theorem fixed_assign : Fixed F (assign (X:=X) (F:=F)) := by circuit

def maxRow (w : Rows) := max w.1.1 w.2.1
theorem side_le (w : Rows) (β : Bool) : (side w β).1 ≤ maxRow w := by
  cases β
  · exact le_max_right _ _
  exact le_max_left _ _

theorem step_guard (v : Sensor F X) (z : Word F X) :
    (step v z).1.1.1 = st z ∧
    (step v z).1.2 = Scan.charge v (scanData z)/(st z).1.amt ∧
    Scan.charge v (scanData z) ≤ maxRow (st z).1.tile+1 := by
  have x : Scan.limit (scanData z) ≤ maxRow (st z).1.tile :=
    (min_le_right _ _).trans (side_le _ _)
  have y := Nat.succ_le_succ ((Nat.sub_le _ (Scan.first v (scanData z))).trans x)
  unfold step plan
  dsimp only; split <;> exact ⟨rfl,rfl,y⟩

end Back
end NR15.WP
