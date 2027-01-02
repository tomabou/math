import NR15.Back.Heads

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

abbrev Diff (F : Type) := (Rows × ℕ) × Film F × Vector F × F

def region (x : Diff F) := side x.1.1 (ink x.2.1)
def fresh (x : Diff F) := x.2.1
def mult (x : Diff F) := x.2.2.2
def spent (x : Diff F) := if mult x = 0 then 0 else (region x).1
def place (x : Diff F) := x.1.2
def entry (x : Diff F) (i : ℕ) :=
  cap (bound (fresh x)) (vec (data (fresh x))) i - mult x * cap (place x) (vec x.2.2.1) i
def combine (x : Diff F) := run (fun z => (region z).1)
  (fun z => (region z.1).2 z.2) (fun z => entry z.1 ((region z.1).2 z.2)) x

def delta (x : Diff F) : Film F :=
  if mult x = 0 then fresh x else
    loaded (fillHead (fresh x).1 (combine x)) (place x)

theorem quick_combine : Quick F (fun z : Diff F => (region z).1) combine :=
  quick_run (by circuit) (by circuit) (by unfold entry cap;circuit)

theorem quick_delta : Quick F (spent (F:=F)) delta := by
  have z := ((Quick.fixed _ Fixed.var).pair quick_combine).thenFixed
    (show Fixed F (fun y : Diff F × Vector F =>
      loaded (fillHead (fresh y.1).1 y.2) (place y.1)) by circuit)
  have h := Quick.choice (show Fixed F (fun y : Diff F => decide (mult y = 0)) by circuit)
    (Quick.fixed (fun _ => 0) (show Fixed F (fresh (F:=F)) by circuit)) z
  convert h using 1 <;> ext <;> simp [spent,delta]

theorem delta_spec (e : ClearFilm g f₀ i a) (q : Only R g.hue a (g.ink i))
    (p : Only R g.hue b (g.ink j)) (c : Seen R g.hue rows)
    (v : t ≠ 0 → g.ink i = g.ink j ∧ g.lo ≤ i ∧ Shown v₀ g.hi b)
    (r : Short R (a - t • b) g.hi) :
    ClearFilm g (delta ((rows,g.hi),f₀,v₀,t)) i (a - t • b) := by
  rw [delta]
  change ClearFilm g (if t = 0 then f₀ else _) i _
  by_cases w : t = 0
  · rw [ite_eq_left w,w,zero_smul,sub_zero];exact e
  rw [ite_eq_right w]
  obtain ⟨x,y,d⟩ := v w
  rw [← x] at p
  have u : Data (combine ((rows,g.hi),f₀,v₀,t)) (a - t • b) := by
    apply fill
    · change Lists (side rows (ink f₀)).2 (side rows (ink f₀)).1 _
      rw [e.ink]
      exact (q.minus p t).lists c
    intro k _
    change cap (bound f₀) (vec (data f₀)) _ - t * cap g.hi (vec v₀) _ = _
    rw [(e.raw y).1.eq,d.eq];rfl
  have r₀ : Raw g (loaded (fillHead f₀.1 (combine ((rows,g.hi),f₀,v₀,t))) g.hi)
      (a - t • b) := ⟨show_data u (q.minus p t).1 r,rfl,g.window.le⟩
  exact ⟨⟨e.ticket,e.ink,.inr r₀,fun l => False.elim (y.not_gt l),e.mem⟩,.inr r₀⟩

end Back
end NR15.WP
