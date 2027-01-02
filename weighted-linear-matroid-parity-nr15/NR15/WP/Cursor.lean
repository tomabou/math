import NR15.WP.Diagonal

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

def Beyond (μ : Span) (u : ℕ) (a : Col F) (s : ℕ → ℕ) (b : ℕ) :=
  ∀ j < μ.1, u ≤ j → a (μ.2 j) ≠ 0 → s (μ.2 j) = s b

theorem beyond_all (μ : Span) (a : Col F) (s : ℕ → ℕ) (b : ℕ) :
    Beyond μ μ.1 a s b := fun _ h e => False.elim (h.not_ge e)

theorem Beyond.adjust (v : Beyond μ u a s i) (g : ∀ j, s j = s i → r j = r k) :
    Beyond μ u a r k := fun _ l e t => g _ (v _ l e t)

theorem Beyond.crop {v₁ : Col F} (v : Beyond μ u a s i) (g : ∀ j, s j = s i → v₁ j = 0)
    (w : ∀ j < μ.1, a (μ.2 j) = 0 → v₁ (μ.2 j) = 0) :
    Beyond μ u v₁ r k := by
  intro j l e y
  exact False.elim (y (g _ (v j l e (fun z => y (w _ l z)))))

abbrev Cursor (F X : Type) := (Span × ℕ) × (ℕ × Heap × ℕ) × X × Ref F
namespace Cursor
variable {z₀ : Cursor F X}
def addr (z : Cursor F X) (j : ℕ) := z.1.1.2 j
def label (z : Cursor F X) (j : ℕ) := Heap.label z.2.1.1 z.2.1.2.1 j
def value (v : Sensor F X) (z : Cursor F X) := readAt (v.value z.2.2.1) z.2.2.2
def test (v : Sensor F X) (z : Cursor F X × ℕ) :=
  decide (label z.1 (addr z.1 z.2) ≠ label z.1 z.1.2.1.2.2) &&
    decide (value v z.1 (addr z.1 z.2) ≠ 0)
def fee (v : Sensor F X) (z : Cursor F X) := z.2.1.1 + v.width z.2.2.1
def find (v : Sensor F X) (z : Cursor F X) := seek (test v) z z.1.2
def count (v : Sensor F X) (z : Cursor F X) := z.1.2 - find v z + 1
def main (v : Sensor F X) (z : Cursor F X) :=
  let r := find v z
  (r,if r = 0 then 0 else addr z (r-1)+1)

theorem quick_test (v : Sensor F X) :
    Quick F (fun z : Cursor F X × ℕ => fee v z.1) (test v) := by
  let D := Cursor F X × ℕ
  let g (z : D) := (z.1.2.2.1,z.1.2.2.2,addr z.1 z.2)
  let t (z : D) := decide (label z.1 (addr z.1 z.2) ≠ label z.1 z.1.2.1.2.2)
  have p : Quick F (fun z : D => z.1.2.1.1) t := by unfold t label Heap.label; quick
  have q := v.locate.compose (show Fixed F g by unfold g; circuit)
  exact ((p.enlarge (e':=fun z => fee v z.1) (fun _ => Nat.le_add_right _ _)).pair
    (q.enlarge (fun _ => Nat.le_add_left _ _))).thenFixed
      (show Fixed F (fun y : Bool × F => y.1 && decide (y.2 ≠ 0)) by circuit)

theorem quick_main (v : Sensor F X) :
    Quick F (fun z => count v z*(fee v z+1)) (main v) := by
  have q := Quick.seeked (b:=fee v) (quick_test v)
    (show Fixed F (fun z : Cursor F X => z.1.2) by circuit)
  exact ((Quick.fixed _ Fixed.var).pair q).thenFixed
    (show Fixed F (fun t : Cursor F X × ℕ =>
      (t.2,if t.2 = 0 then 0 else addr t.1 (t.2-1)+1)) by circuit)

end Cursor

end NR15.WP
