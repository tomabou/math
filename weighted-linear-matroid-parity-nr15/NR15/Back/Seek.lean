import NR15.Back.Table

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

namespace Request
def pinOf (z : Request F) := z.1.1
def left (z : Request F) := z.1.2
def source (z : Request F) := z.2.1
def dest (z : Request F) := z.2.2
def capBy (z : Request F) (k : ℕ) : Request F := ((pinOf z,k),source z,dest z)
def kid (z : Request F) (v : Film F) (k : ℕ) : Request F := ((pinOf z,k),v,dest z)
end Request

namespace Scan
open Settings Request

def config (z : Scan F X) := z.1.1
def height (z : Scan F X) := tall (config z)
def span (z : Scan F X) := part (config z) (source z.2)
def addr (z : Scan F X) (i : ℕ) := (span z).2 i
def limit (z : Scan F X) := min (left z.2) (span z).1
def lead (z : Scan F X) (j : ℕ) := Union.lead (height z) (pinOf z.2) j
def skip (z : Scan F X) (j : ℕ) := muted (height z) z.1.2 (dest z.2) (lead z j)
def probeAt (z : Scan F X × ℕ) :=
  (board (config z.1),address (source z.1.2),addr z.1 z.2)
def eligible (z : Scan F X × ℕ) := !skip z.1 (addr z.1 z.2)
def test (v : Sensor F X) (z : Scan F X × ℕ) :=
  eligible z && decide (readAt (v.value (probeAt z).1) (probeAt z).2.1 (probeAt z).2.2 ≠ 0)

def first (v : Sensor F X) (z : Scan F X) := seek (test v) z (limit z)
def cursor (v : Sensor F X) (z : Scan F X) := first v z - 1
def charge (v : Sensor F X) (z : Scan F X) := limit z - first v z + 1
def cost (v : Sensor F X) (z : Scan F X) := height z + v.width (board (config z))
def peek (z : Scan F X) (k : ℕ) :=
  let i := addr z (k-1)
  (k,i,lead z i)
def search (v : Sensor F X) (z : Scan F X) := peek z (first v z)

theorem quick_eligible : Quick F (fun z : Scan F X × ℕ => height z.1) eligible := by
  unfold eligible skip muted lead Union.lead Union.get Union.key Heap.label; quick

theorem quick_peek : Quick F (fun z : Scan F X × ℕ => height z.1)
    (fun z => peek z.1 z.2) := by
  unfold peek lead Union.lead Union.get Union.key Heap.label
  dsimp only
  quick

theorem cost_test {U : Type} {t b : U → ℕ} {l : U → Bool} {a : U → F}
    (p : Quick F t l) (q : Quick F b a) :
    Quick F (fun z => t z + b z) (fun z => l z && decide (a z ≠ 0)) :=
  ((p.enlarge (e':=fun z => t z + b z) (fun _ => Nat.le_add_right ..)).pair
    (q.enlarge (fun _ => Nat.le_add_left ..))).thenFixed
    (show Fixed F (fun y : Bool × F => y.1 && decide (y.2 ≠ 0)) by circuit)

theorem quick_test (v : Sensor F X) :
    Quick F (fun z : Scan F X × ℕ => cost v z.1) (test v) :=
  cost_test quick_eligible (v.locate.compose
    (show Fixed F (probeAt (F:=F) (X:=X)) by circuit))

theorem quick_search (v : Sensor F X) :
    Quick F (fun z => charge v z*(cost v z+1)) (search v) := by
  have q := Quick.seeked (b:=cost v) (quick_test v)
    (show Fixed F (limit (F:=F) (X:=X)) by circuit)
  refine ((Quick.fixed _ Fixed.var).pair q).after quick_peek (fun z => ?_)
  change height z ≤ (limit z - first v z + 1) * _
  exact ((Nat.le_add_right _ _).trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem upper (v : Sensor F X) (z : Scan F X) : first v z ≤ limit z := seek_le ..
end Scan

end Back
end NR15.WP
