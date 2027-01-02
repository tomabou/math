import NR15.WP.Bag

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

abbrev Pin := Bag ℕ
variable {d₁ d₂ d₃ : Pin}

def lead (h : ℕ) (d : Pin) (i : ℕ) := if get h d i = 0 then key h d i else get h d i-1

def start (a : Mem ℕ) : Pin := ((a,Forest.zero),fun _ => 0)
def link (h : ℕ) (d : Pin) (i j : ℕ) :=
  put h d i j (min (lead h d i) (lead h d j)+1)

structure Valid (n h : ℕ) (d : Pin) : Prop where
  legal : Legal n h d.1
  low : ∀ i < n, lead h d i ≤ i
  eq : ∀ i < n, key h d (lead h d i) = key h d i

theorem lead_start (a : Mem ℕ) (h : ℕ) : lead h (start a) = seed a := by
  funext i
  change Heap.label h (a,Forest.zero) i = _
  rw [beginning]

theorem valid_start {a : Mem ℕ} (l : n < 2^h)
    (v : ∀ i < n, seed a i ≤ i) (e : ∀ i < n, seed a (seed a i) = seed a i) :
    Valid n h (start a) := by
  refine ⟨new l (fun i t => (v _ t).trans_lt t),?_,?_⟩
  · rw [lead_start];exact v
  rw [lead_start,show key h (start a) = seed a from beginning]
  exact e

theorem lead_eq (t : key h d₁ i = key h d₁ j) : lead h d₁ i = lead h d₁ j := by
  rw [lead,lead,get_same t,t]

theorem Valid.lt (g : Valid n h d₁) (x : i < n) : lead h d₁ i < n :=
  (g.low i x).trans_lt x

theorem Valid.same (g : Valid n h d₁) (x : i < n) (y : j < n) :
    key h d₁ i = key h d₁ j ↔ lead h d₁ i = lead h d₁ j :=
  ⟨lead_eq,fun z => (g.eq _ x).symm.trans ((congrArg _ z).trans (g.eq _ y))⟩

theorem Valid.linked (g : Valid n h d₁) (x : i < n) (y : j < n) (z : k < n)
    (m : near (key h d₁) i j k) :
    lead h (link h d₁ i j) k = min (lead h d₁ i) (lead h d₁ j) := by
  rw [lead,link,g.legal.same x y z m];simp

theorem Valid.apart (g : Valid n h d₁) (x : i < n) (y : j < n) (z : k < n)
    (m : ¬near (key h d₁) i j k) :
    lead h (link h d₁ i j) k = lead h d₁ k := by
  have a : key h (link h d₁ i j) k = key h d₁ k := (g.legal.locate x y z).2 m
  rw [lead,a,lead,link,g.legal.other x y z m]

theorem Valid.join (g : Valid n h d₁) (x : i < n) (y : j < n) :
    Valid n h (link h d₁ i j) := by
  refine ⟨g.legal.join x y,?_,?_⟩
  · intro k z
    by_cases m : near (key h d₁) i j k
    · rw [g.linked x y z m]
      rcases m with t|t
      · exact le_trans (min_le_left ..) ((lead_eq t) ▸ g.low k z)
      exact le_trans (min_le_right ..) ((lead_eq t) ▸ g.low k z)
    rw [g.apart x y z m];exact g.low _ z
  intro k z
  by_cases m : near (key h d₁) i j k
  · rw [g.linked x y z m,link]
    rcases min_choice (lead h d₁ i) (lead h d₁ j) with eq|eq <;> rw [eq]
    · exact (g.legal.get_iff x y (g.lt x) z).mpr (.inr ⟨.inl (g.eq _ x),m⟩)
    exact (g.legal.get_iff x y (g.lt y) z).mpr (.inr ⟨.inr (g.eq _ y),m⟩)
  rw [g.apart x y z m,link]
  exact (g.legal.get_iff x y (g.lt z) z).mpr (.inl (g.eq _ z))

theorem quick_lead : Quick F (fun x : ℕ × Pin × ℕ => x.1)
    (fun x => lead x.1 x.2.1 x.2.2) := by
  unfold lead get key Heap.label;quick

theorem quick_link : Quick F (fun x : ℕ × Pin × ℕ × ℕ => x.1)
    (fun x => link x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold link put lead get key Heap.join Heap.label;quick

end Union
end NR15.WP
