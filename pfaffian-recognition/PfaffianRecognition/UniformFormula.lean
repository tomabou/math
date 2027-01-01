import PfaffianRecognition.UniformField

/-!
# Fixed tests and finite lists

The polynomial and its arity are independent of the dimensions. The code
that supplies its coordinates may depend on them through a single tree.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank WS
open scoped Classical
local instance : Height Bit := trivialHeight Bit

variable {F : Type} [Field F] [Height F] {R X : Dim → Type}
  {B : ∀ i, Backend F Bit (R i)}
  [∀ i, Carrier F (X i)]
  {m H a b : Dim → ℕ} {P : ∀ i, X i → Prop}
  {d k : ℕ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def tree {X Y R : Type} [Carrier F X] [Carrier F Y]
    {P : X → Prop} {f : X → Y} {n : ℕ} (A : Backend F Bit R) (e : Cert F P f n) : Tree :=
  erase (e.lower A).code

theorem formula (s : Fixed B) {D : ∀ i, X i → Data d k F} (e : Formula d k)
    (c : ∀ i j, Cert F (P i) (fun x => D i x j) (a i))
    (h : ∀ i x, P i x → ∀ j, ht (D i x j) ≤ H i)
    (hc : ∀ j, Uniform fun i => tree (B i) (c i j)) :
    Uniform fun i => tree (B i) (e.cert (D := D i) (c i) (h i)) := by
  cases s
  induction e with
  | zero | one | neg | add | mul => trace_tree
  | coord j => exact hc j

theorem listAll {α : Type} (p : ∀ i, X i → α → Prop)
    (c : ∀ i j, Cert F (P i) (fun x => decide (p i x j)) (b i))
    (hc : ∀ j, Uniform fun i => tree (B i) (c i j)) (l : List α) :
    Uniform fun i => tree (B i) (certAllList (p i) (c i) l) := by
  induction l with
  | nil => trace_tree
  | cons j l ih =>
    have hj := hc j
    trace_tree

theorem checkAll (p : ∀ i, X i → Fin k → Prop)
    (c : ∀ i j, Cert F (P i) (fun x => decide (p i x j)) (b i))
    (hc : ∀ j, Uniform fun i => tree (B i) (c i j)) :
    Uniform fun i => tree (B i) (certAll (p i) (c i)) :=
  listAll p c hc (List.finRange k)

@[simp] theorem tree_congr {X Y R : Type} [Carrier F X] [Carrier F Y]
    {P : X → Prop} {f g : X → Y} {n : ℕ} (A : Backend F Bit R) (e : Cert F P f n)
    (h : ∀ x, P x → f x = g x) : tree A (e.congr h) = tree A e := rfl

theorem strict {f : ∀ i, X i → Fin k → Fin (m i)}
    (c : ∀ i j, Cert F (P i) (fun x => f i x j) (a i))
    (hc : ∀ j, Uniform fun i => tree (B i) (c i j)) :
    Uniform fun i => tree (B i) (certStrict (f := f i) (c i)) := by
  simp only [certStrict,tree_congr]
  apply checkAll
  intro j
  simp only [tree_congr]
  apply checkAll
  intro r
  simp only [tree_congr]
  have hj := hc j
  have hr := hc r
  by_cases h : j < r
  · simp only [h,↓reduceDIte]
    trace_tree
  · simp only [h,↓reduceDIte]
    trace_tree

theorem fixed_nonzero (s : Fixed B) (hm : PBound Dim.size m)
    {D : ∀ i, X i → Data d (m i) F} (t : Test d)
    (c : ∀ i, Cert F (P i) (D i) (a i))
    (h : ∀ i x, P i x → ∀ j, ht (D i x j) ≤ H i)
    (f : ∀ i, X i → Fin t.arity → Fin (m i))
    (r : ∀ i j, Cert F (P i) (fun x => f i x j) (b i))
    (hc : Uniform fun i => tree (B i) (c i))
    (hr : ∀ j, Uniform fun i => tree (B i) (r i j)) :
    Uniform fun i => tree (B i) (certNonzero t (c i) (h i) (f i) (r i)) := by
  let E (i : Dim) (x : X i) := D i x ∘ push (f i x)
  let read (i : Dim) (j : Entry d t.arity) :=
    (c i).read (((r i j.1.1).pair (Cert.fin j.1.2)).pair ((r i j.2.1).pair (Cert.fin j.2.2)))
  have readFixed (j : Entry d t.arity) : Uniform fun i => tree (B i) (read i j) := by
    have h1 := hr j.1.1
    have h2 := hr j.2.1
    trace_tree
  have w := formula s (D := E) (H := H) (Formula.ofPoly t.poly) read
    (fun i x hx _ => h i x hx _) readFixed
  cases s
  trace_tree

end Pfaffian.Template
