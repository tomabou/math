import NR15.WP.Parse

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

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

def save (s : State F X) (x : Head F) (k : ℕ) : State F X :=
  (s.1,dsu s,store (cell s) (ticket x) (x,k))

def fresh (s : State F X) (x : Head F) :=
  decide (limit s ≤ ticket x) && decide (keyAt s (ticket x) = 0)

def initData (s : State F X) (x : Head F) := (panel s (kind x),vec (col x))
def measured (s : State F X) (x : Head F) := hi (clean (initData s x))
def assign (s : State F X) (x : Head F) :=
  if fresh s x then save s x (measured s x) else s
def work (s : State F X) (x : Head F) :=
  if fresh s x then (panel s (kind x)).1 else 0
def setup (s : State F X) (x : Head F) (l : Queue F) :=
  output (assign s x) l (work s x / rate s) (blank F)
def preload (x : Word F X) := setup (st x) (obj x) (rest x)
def fee (x : Word F X) := work (st x) (obj x)

theorem quick_preload : Quick F (fee (F:=F) (X:=X)) preload := by
  have p := quick_clean.use (show Fixed F
    (fun x : Word F X => initData (st x) (obj x)) by circuit)
    (show Fixed F (fun x : Word F X × Vector F =>
      save (st x.1) (obj x.1) (hi x.2)) by circuit)
  have h := Quick.choice
    (show Fixed F (fun x : Word F X => fresh (st x) (obj x)) by circuit)
    p (Quick.fixed (fun _ => 0) (show Fixed F (st (F:=F) (X:=X)) by circuit))
  exact ((Quick.fixed _ Fixed.var).pair h).thenFixed
    (show Fixed F (fun x : Word F X × State F X =>
      output x.2 (rest x.1) (fee x.1 / rate (st x.1)) (blank F)) by circuit)

def Install (R : Finset ℕ) (s : State F X) (x : Head F) (mn mx : ℕ) (a : Col F) :=
  atId s (ticket x) = x ∧ EndAt (pane R mn mx) a (tip s (ticket x))

theorem install (w : Window R V γ mn mx (slab s₀)) (x : Only R γ a (kind x₁))
    (y : ShowAt (pane R mn mx) (vec (col x₁)) a)
    (t : fresh s₀ x₁ = true) : Install R (assign s₀ x₁) x₁ mn mx a := by
  have e : Data (clean (initData s₀ x₁)) (crop mn mx a) := by
    apply fill ((x.crop _ _).lists w.seen)
    intro i h
    have g := w.lists (kind x₁) i h
    obtain ⟨_,_,l,k⟩ := w.short g
    exact (y _ g).trans (crop_at l k).symm
  rw [assign,ite_eq_left t]
  simpa [Install,save,atId,tip,cell,measured] using e.endAt x.1

end Front
end NR15.WP
