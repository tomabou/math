import NR15.Back.Vector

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

/-- A lazy old column is a direct reference. An arithmetic column is
an array with a cutoff. Either one occupies one ticket. -/
abbrev Film (F : Type) := Head F × Bool × ℕ

def idOf (x : Film F) := ticket x.1
def ink (x : Film F) := kind x.1
def key (x : Film F) := name x.1
def lazy (x : Film F) := x.2.1
def bound (x : Film F) := x.2.2
def data (x : Film F) := col x.1
def address (x : Film F) : Ref F :=
  if lazy x then direct F (idOf x) else raw (vec (data x)) (bound x)
def short (x : Film F) (k : ℕ) : Film F := (x.1,lazy x,min (bound x) k)
def visible (x : Film F) : Bool :=
  lazy x || (decide (0 < lo (data x)) && decide (lo (data x) ≤ bound x))
def shift (a mn i : ℕ) := if i < mn then i else a+i
def outgoing (base mn : ℕ) (x : Film F) : Film F :=
  (((idOf x,shift base mn (idOf x)),ink x,data x),lazy x,mn)
def reserve (i : ℕ) (x : Film F) := hold i (address x)
def dormant (x : Head F) : Film F := (x,true,0)
def loaded (x : Head F) (u : ℕ) : Film F := (x,false,u)
def fillHead (x : Head F) (v : Vector F) : Head F := (x.1,kind x,v)
def main (mn mx : ℕ) (x : Head F) := if ticket x < mn then dormant x else loaded x mx
def sideCol (mx : ℕ) (x : Head F) := if ticket x < mx then dormant x else loaded x mx
def shell (F : Type) [Field F] := dormant (emptyHead F)
variable {f₀ f₁ f₂ : Film F}

/-- Input definition. The window data supply nominal, possibly
unloaded, older tickets. Loaded letters carry their full values. -/
def Raw (g : Book R V A sens) (x : Film F) (a : Col F) :=
  Shown (data x) (bound x) a ∧ lazy x = false ∧ g.lo ≤ bound x

structure Nominal (g : Book R V A sens) (x : Film F) (a : Col F) : Prop where
  mem : idOf x ∈ g.domain
  early : idOf x < g.hi
  eq : g.val (idOf x) = a
  direct : lazy x = true

def FilmAt (g : Book R V A sens) (x : Film F) (a : Col F) :=
  Nominal g x a ∨ Raw g x a

def Visible (g : Book R V A sens) (x : Film F) (a : Col F) :=
  (Nominal g x a ∧ idOf x < g.lo) ∨ Raw g x a

theorem Raw.shown (h : Raw g f₀ a) : Shown (data f₀) (bound f₀) a := h.1

theorem Raw.read (h : Raw g f₀ a) (M : Columns F) : readAt M (address f₀) = a := by
  rw [address,ite_eq_right (by simp [h.2.1])]
  exact h.1.read M

theorem Raw.short (h : Raw g f₀ a) (v : g.lo ≤ k) : Raw g (short f₀ k) (cap k a) :=
  ⟨h.1.trim k,h.2.1,le_min h.2.2 v⟩

theorem Nominal.read (h : Nominal g f₀ a) : readAt A (address f₀) = a := by
  have y := g.genuine _ h.mem h.early
  rw [address,ite_eq_left h.direct,← h.eq,y.2.2.2]
  exact column y.1 g.dag (y.2.2.2 ▸ (g.mono _ h.mem).1)

theorem FilmAt.read (h : FilmAt g f₀ a) : readAt A (address f₀) = a :=
  h.elim Nominal.read fun v => v.read A

theorem FilmAt.panel (h : FilmAt g f₀ a) :
    ShowAt g.zone (readAt (sens.value g.env.2.2) (address f₀)) a := by
  rcases h with w|w
  · rw [address,ite_eq_left w.direct,← w.eq]
    exact g.sense _ w.mem w.early
  rw [w.read];exact fun _ _ => rfl

theorem Visible.used (h : Visible g f₀ a) : FilmAt g f₀ a := h.imp_left And.left

theorem Visible.short (h : Visible g f₀ a) (v : g.lo ≤ k) : Visible g (short f₀ k) (cap k a) := by
  rcases h with ⟨w,r⟩|w
  · have t := restricted (g.mono _ w.mem).1 ((Book.small w.mem).up (r.le.trans v))
    rw [← w.eq,t]
    exact .inl ⟨⟨w.mem,w.early,rfl,w.direct⟩,r⟩
  exact .inr (w.short v)

theorem Visible.test (h : Visible g f₀ a) (t : On R a) :
    visible f₀ = true ↔ Present R a := by
  rcases h with ⟨w,_⟩|w
  · rw [← w.eq]
    exact iff_of_true (by simp [visible,w.direct]) (g.live _ w.mem)
  rw [w.1.live t]
  simp [visible,w.2.1]

end Back
end NR15.WP
