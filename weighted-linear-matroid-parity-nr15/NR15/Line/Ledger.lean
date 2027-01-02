import NR15.Line.Letter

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
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}


structure Log (F : Type) where
  used : Finset ℕ
  data : Mem (Vector F)

variable {a₀ a₁ a₂ : Log F}
namespace Log
def none (F : Type) [Field F] : Log F := ⟨∅,fun _ => empty F⟩
def Fresh (d : Level M) (s : Log F) (i : ℕ) := d.cut ≤ i ∧ i ∉ s.used
instance (d : Level M) (s : Log F) (i : ℕ) : Decidable (Fresh d s i) := by
  unfold Fresh; infer_instance

def push (d : Level M) (s : Log F) (x : Head F) : Log F :=
  if Fresh d s (ticket x) then ⟨insert (ticket x) s.used,store s.data (ticket x) (col x)⟩
  else s
def send (d : Level M) (s : Log F) (x y : Head F) : Log F := (s.push d x).push d y

def Valid (d : Level M) (p : Atlas R V A) (s : Log F) :=
  ∀ i ∈ s.used, d.cut ≤ i ∧ ∃ a, Letter d p (d.token i (s.data i)) a

def Covered (d : Level M) (q : Atlas R V A) (T : Caps) (s : Log F) :=
  ∀ i ∈ s.used, Granted d q T (d.token i (s.data i))

def Same (s : Log F) (x : Head F) := ticket x ∈ s.used → s.data (ticket x) = col x
def Consistent (s : Log F) (x y : Head F) :=
  s.Same x ∧ s.Same y ∧ (ticket x = ticket y → col x = col y)

structure Rises (s t : Log F) : Prop where
  sub : s.used ⊆ t.used
  eq : ∀ i ∈ s.used, t.data i = s.data i

theorem Rises.refl (s : Log F) : Rises s s := ⟨Subset.refl _,fun _ _ => rfl⟩
theorem Rises.trans (x : Rises a₀ a₁) (y : Rises a₁ a₂) : Rises a₀ a₂ :=
  ⟨x.sub.trans y.sub,fun i w => (y.eq _ (x.sub w)).trans (x.eq _ w)⟩

theorem Rises.push (s : Log F) (d : Level M) (x : Head F) :
    Rises s (s.push d x) := by
  rw [Log.push]
  split
  next e =>
    exact ⟨subset_insert ..,fun i h => store_other _ _ (fun y => e.2 (y ▸ h))⟩
  exact .refl _

theorem Rises.send (s : Log F) (d : Level M) (x y : Head F) :
    Rises s (s.send d x y) := (push ..).trans (push ..)

theorem pushed (d : Level M) (s : Log F) (x : Head F) :
    i ∈ (s.push d x).used ↔ i ∈ s.used ∨ i = ticket x ∧ d.cut ≤ i := by
  rw [push]
  split
  next e =>
    have v := e.1
    simp only [mem_insert];grind
  next e => unfold Fresh at e;grind

theorem contents (h : a₀.Same x₁) (d : Level M) (e : d.cut ≤ ticket x₁) :
    (a₀.push d x₁).data (ticket x₁) = col x₁ := by
  rw [push]
  split
  · exact store_same ..
  next v => exact h (by_contra fun u => v ⟨e,u⟩)

theorem Same.push (h : a₀.Same x₂) (v : ticket x₁ = ticket x₂ → col x₁ = col x₂)
    (d : Level M) : (a₀.push d x₁).Same x₂ := by
  intro t
  rcases (pushed d a₀ x₁).mp t with e|e
  · exact ((Rises.push _ _ _).eq _ e).trans (h e)
  rw [Log.push]
  split
  · simp only [e.1,store_same,v e.1.symm]
  next w =>
    have n : ticket x₁ ∈ a₀.used := by_contra fun u => w ⟨e.1 ▸ e.2,u⟩
    exact h (e.1.symm ▸ n)

theorem Valid.later (h : Valid D₀ p a₀) (w : p.Next q) : Valid D₀ q a₀ := by
  intro i t;obtain ⟨u,a,v⟩ := h _ t;exact ⟨u,a,v.later w⟩

theorem Valid.free (h : Valid D₀ p a₀) (w : p.Fresh (D₀.key i)) : i ∉ a₀.used := by
  intro t; obtain ⟨_,_,y⟩ := h i t;exact y.active w

theorem Valid.old (h : Valid D₀ p a₀) (w : ticket x₁ < D₀.cut) : a₀.Same x₁ :=
  fun z => False.elim (w.not_ge (h _ z).1)

theorem Valid.push (h : Valid D₀ p a₀) (v : Letter D₀ p x₁ a) :
    Valid D₀ p (a₀.push D₀ x₁) := by
  rw [Log.push]
  split
  next u =>
    intro i t
    rcases mem_insert.mp t with rfl|s
    · exact ⟨u.1,a,by dsimp only;rw [store_same,v.form];exact v⟩
    dsimp only;rw [store_other _ _ (show i ≠ ticket x₁ from fun e => u.2 (e ▸ s))]
    exact h i s
  exact h

theorem Covered.push (h : Covered D₀ p T a₀) (v : Granted D₀ p T x₁)
    (l : Letter D₀ q x₁ a) : Covered D₀ p T (a₀.push D₀ x₁) := by
  rw [Log.push]
  split
  next u =>
    intro i t
    rcases mem_insert.mp t with rfl|s
    · dsimp only;rw [store_same,l.form];exact v
    dsimp only;rw [store_other _ _ (show i ≠ ticket x₁ from fun e => u.2 (e ▸ s))]
    exact h i s
  exact h
end Log

end Line
end NR15.WP
