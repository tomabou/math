import NR15.Back.Driver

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

open Back
namespace Line


/-- Common numerical names of a stack of windows. All ticket
indices lie below N, and the heap includes the private name stripes. -/
structure Model (R V : Finset ℕ) (A : Columns F) where
  dag : DP.Open R V A
  old : ℕ → ℕ
  heads : Heads V old
  hue : ℕ → Bool
  ink : ℕ → Bool
  tickets : ℕ
  names : ℕ
  small : ∀ i ∈ V, i < tickets
  ordered : tickets ≤ names
  energy : Bool → ℕ
  conf : Source.Params
  valid : 0 < conf.1.2
  mono : ∀ i ∈ V, Only R hue (A i) (ink i)
  heap : names < 2^conf.1.1

variable {M : Model R V A}
def Model.scale (m : Model R V A) := m.conf.1.2
def Model.bank (m : Model R V A) (p : Atlas R V A) (T : Caps) :=
  Patron p m.old m.ink T
def Model.sufficient (m : Model R V A) (p : Atlas R V A) (T : Caps) (i : ℕ) :=
  Full p m.old m.ink T i
def Model.allow (m : Model R V A) (p : Atlas R V A) (T : Caps) (i : ℕ) :=
  White p m.old m.ink T i
def Model.prize (m : Model R V A) (T : Caps) (u : ℕ) (a b : Col F) : Prop :=
  Award R V A m.old m.ink T u a b
def Model.Desk (m : Model R V A) (root : ℕ) (L : List (Action F)) (p : Atlas R V A)
    (r : Reply F) := WP.Desk m.names m.conf root L p r
def Model.Hit (m : Model R V A) (root : ℕ) (L : List (Action F)) (p : Atlas R V A)
    (r : Reply F) (a b : Col F) := WP.Hit m.names m.conf root L p r a b
def Model.charged (m : Model R V A) (T : Caps) (i : ℕ) := i ∈ T (m.ink i)

theorem Model.colored (m : Model R V A) : Bipartite R V A m.hue m.ink :=
  fun i h => (m.mono i h).2

/-- One interval of private names reserved for inputs of a stage. -/
structure Level (M : Model R V A) where
  cut : ℕ
  start : ℕ
  sep : M.tickets ≤ start
  fit : start + M.tickets ≤ M.names

variable {D₀ : Level M}

def Level.key (d : Level M) (i : ℕ) := shift d.start d.cut i
def Level.fee (_d : Level M) (i : ℕ) := M.energy (M.ink i)
def Level.token (d : Level M) (i : ℕ) (v : Vector F) : Head F :=
  ((i,d.key i),M.ink i,v)

theorem Level.real (e : i < D₀.cut) : D₀.key i = i := ite_eq_left e
theorem Level.extra (e : D₀.cut ≤ i) : D₀.key i = D₀.start + i := ite_eq_right e.not_gt

theorem Level.lt (d : Level M) (e : i < M.tickets) : d.key i < M.names := by
  have w := d.fit
  unfold key shift;split <;> omega

theorem Level.inj (d : Level M) (_e : i < M.tickets) (h : j < M.tickets)
    (t : d.key i = d.key j) : i = j := by
  have v := d.sep
  unfold key shift at t
  split_ifs at t <;> omega

theorem Level.token_eq (d : Level M) (x : Head F)
    (h : name x = d.key i) (u : ticket x = i) (w : kind x = M.ink i) :
    x = d.token i (col x) := by
  rw [token,← h,← w,← u];rfl

end Line
end NR15.WP
