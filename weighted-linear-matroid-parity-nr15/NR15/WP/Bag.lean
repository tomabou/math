import NR15.WP.Legal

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

namespace Union
variable {b₀ b₁ : Heap} {f₀ f₁ : ℕ → ℕ} {κ : Type}

abbrev Bag (κ : Type) := Heap × Mem κ
def key (h : ℕ) (d : Bag κ) := Heap.label h d.1
def get (h : ℕ) (d : Bag κ) (i : ℕ) := d.2 (key h d i)

def put (h : ℕ) (d : Bag κ) (i j : ℕ) (x : κ) : Bag κ :=
  (Heap.join h d.1 i j,store (store d.2 (key h d i) x) (key h d j) x)

variable {l₀ l₁ : Bag κ} {e : κ}

theorem get_same (m : key h l₀ i = key h l₀ j) : get h l₀ i = get h l₀ j :=
  congrArg l₀.2 m

theorem Legal.same (g : Legal n h l₀.1) (x : i < n) (y : j < n) (z : k < n)
    (u : near (key h l₀) i j k) : get h (put h l₀ i j e) k = e := by
  change store (store l₀.2 _ _) _ _ (Heap.label h (Heap.join h l₀.1 i j) k) = _
  rcases (g.locate x y z).1 u with w|w
  · rw [w]
    by_cases p : key h l₀ i = key h l₀ j
    · change store _ _ _ (key h l₀ i) = _
      rw [p];simp
    change store _ _ _ (key h l₀ i) = _
    rw [store_other _ _ p];simp [key]
  rw [w];simp [key]

theorem Legal.other (g : Legal n h l₀.1) (x : i < n) (y : j < n) (z : k < n)
    (u : ¬near (key h l₀) i j k) : get h (put h l₀ i j e) k = get h l₀ k := by
  change store (store l₀.2 _ _) _ _ (Heap.label h (Heap.join h l₀.1 i j) k) = _
  rw [(g.locate x y z).2 u]
  change store _ _ _ (key h l₀ k) = _
  rw [store_other _ _ (show key h l₀ k ≠ key h l₀ j from
    fun p => u (.inr p)),store_other _ _ (show key h l₀ k ≠ key h l₀ i from fun p => u (.inl p))]
  rfl

theorem Legal.get_iff (g : Legal n h l₀.1) (x : i < n) (y : j < n) (z : k < n)
    (v : u < n) :
    key h (put h l₀ i j e) k = key h (put h l₀ i j e) u ↔
      key h l₀ k = key h l₀ u ∨ near (key h l₀) i j k ∧ near (key h l₀) i j u :=
  g.identify x y z v

theorem quick_put :
    Quick F (fun x : ℕ × Bag κ × ℕ × ℕ × κ => x.1)
      (fun x => put x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold put key Heap.join Heap.label;quick

end Union
end NR15.WP
