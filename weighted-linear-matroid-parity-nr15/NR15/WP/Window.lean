import NR15.WP.Turnover
import NR15.Run.Seek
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

def pane (R : Finset ℕ) (mn mx : ℕ) := R.filter fun i => mn ≤ i ∧ i < mx

def crop (mn mx : ℕ) (a : Col F) : Col F :=
  fun i => if mn ≤ i then cap mx a i else 0

theorem mem_pane : i ∈ pane R mn mx ↔ i ∈ R ∧ mn ≤ i ∧ i < mx := mem_filter

theorem crop_at (u : mn ≤ i) (w : i < mx) : crop mn mx a i = a i :=
  by rw [crop,ite_eq_left u,cap,ite_eq_left w]

theorem crop_present (h : On R a) (p : crop mn mx a i ≠ 0) : i ∈ pane R mn mx := by
  simp [crop,cap] at p
  exact mem_pane.mpr ⟨h _ p.2.2,p.1,p.2.1⟩

theorem Only.crop (e : Only R γ a β) (mn mx) :
    Only (pane R mn mx) γ (WP.crop mn mx a) β := by
  refine ⟨fun _ h => crop_present e.1 h,fun i h v => ?_⟩
  obtain ⟨j,l,w⟩ := mem_pane.mp h
  rw [crop_at l w] at v
  exact e.2 _ j v

def TraceOf (R : Finset ℕ) (a : Col F) (s : Span) :=
  (∀ i < s.1, s.2 i ∈ R) ∧ (∀ i j, i < j → j < s.1 → s.2 i < s.2 j) ∧
  (∀ j ∈ R, a j ≠ 0 → ∃ i < s.1, s.2 i = j)

structure Window (R V : Finset ℕ) (γ : ℕ → Bool) (mn mx : ℕ) (rows : Rows) : Prop where
  le : mn ≤ mx
  sub : pane R mn mx ⊆ V
  seen : Seen (pane R mn mx) γ rows
  lists : ∀ β, ∀ i < (side rows β).1, (side rows β).2 i ∈ pane R mn mx
  sorted : ∀ β i j, i < j → j < (side rows β).1 →
    (side rows β).2 i < (side rows β).2 j

theorem Window.columns (z : Window R V γ mn mx rows) (p : Only R γ a β) :
    TraceOf (pane R mn mx) a (side rows β) :=
  ⟨z.lists _,z.sorted _,fun i hi v => z.seen i hi β (p.2 i (mem_pane.mp hi).1 v)⟩

theorem Window.short (z : Window R V γ mn mx rows) (v : i ∈ pane R mn mx) :
    i ∈ V ∧ i ∈ R ∧ mn ≤ i ∧ i < mx := ⟨z.sub v,mem_pane.mp v⟩

def ShowAt (H : Finset ℕ) (f : Col F) (a : Col F) := ∀ i ∈ H, f i = a i

theorem ShowAt.smaller (v : ShowAt H d a) (s : S ⊆ H) : ShowAt S d a :=
  fun _ h => v _ (s h)

theorem ShowAt.cut (v : ShowAt H d a) (i : ℕ) : ShowAt H (cap i d) (cap i a) := by
  intro j h; simp [cap,v _ h]

def lowerAt (v : Ref F) (j : ℕ) : Ref F := (v.1,min v.2.1 j,v.2.2)

theorem read_lower (v : Ref F) (i : ℕ) :
    readAt A (lowerAt v i) = cap i (readAt A v) := by
  funext k
  simp only [readAt,lowerAt,cap,lt_min_iff]
  split_ifs <;> grind

def Earlier (s : ℕ → ℕ) (b : ℕ) := ∀ j, s j = s b → b ≤ j

end NR15.WP
