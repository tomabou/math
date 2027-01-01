import FastLDMI.Global.Seek.Sum

/-! # Ambient information records and restriction to a region -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}


structure Same (C : Finset V) (X Y : Info V K) : Prop where
  price : ∀ i ∈ C, X.price i = Y.price i
  height : ∀ i ∈ C, X.height i = Y.height i
  output : ∀ i ∈ C, X.output i = Y.output i
  physical : ∀ i ∈ C, X.physical i = Y.physical i
  transform : ∀ i ∈ C, X.transform i = Y.transform i
  grade : ∀ i ∈ C, X.grade i = Y.grade i

def gather (m : V → V) (g : V → Info V K) : Info V K where
  price i := (g (m i)).price i
  height i := (g (m i)).height i
  output i := (g (m i)).output i
  physical := Matrix.of fun i => (g (m i)).physical i
  transform := Matrix.of fun i => (g (m i)).transform i
  grade := Matrix.of fun i => (g (m i)).grade i

theorem assembled (C : Finset V) (m : V → V) (g : V → Info V K) (i : V) :
    Same (part C m i) (g i) (gather m g) := by
  constructor <;> intro j t <;> simp [(mem_part.mp t).2,gather] <;> funext k <;> simp [(mem_part.mp t).2]

namespace Same
theorem reflexive (C : Finset V) (X : Info V K) : Same C X X := by
  constructor <;> intros <;> rfl

variable (f : Same C X Y)
include f

theorem symm : Same C Y X :=
  ⟨fun _ t => (f.price _ t).symm,fun _ t => (f.height _ t).symm,fun _ t => (f.output _ t).symm,
    fun _ t => (f.physical _ t).symm,fun _ t => (f.transform _ t).symm,fun _ t => (f.grade _ t).symm⟩

theorem trans (g : Same C Y Z) : Same C X Z :=
  ⟨fun _ t => (f.price _ t).trans (g.price _ t),fun _ t => (f.height _ t).trans (g.height _ t),
    fun _ t => (f.output _ t).trans (g.output _ t),fun _ t => (f.physical _ t).trans (g.physical _ t),
    fun _ t => (f.transform _ t).trans (g.transform _ t),fun _ t => (f.grade _ t).trans (g.grade _ t)⟩

theorem quote (b : Bool) (i : V) (s : i ∈ C) : Clay.quote X b i = Clay.quote Y b i := by
  simp [Clay.quote,f.height _ s,f.price _ s]

theorem visible (z : Visible C d.real F₀ X) : Visible C d.real F₀ Y :=
  fun _ t => (z _ t).trans (f.physical _ t)

theorem fitted (z : Fits γ H C h X cell) : Fits γ H C h Y cell := by
  refine ⟨fun i p => (z.price i p).trans (f.price i p),fun i p => (z.height i p).trans (f.height i p),?_,?_⟩
  · intro w
    refine (z.matrix w).post fun y k => ⟨fun i t => ?_,k.2⟩
    rw [k.1 i t,mulVec,mulVec,f.transform i t]
  intro i t e y
  rw [← f.output i t]
  exact z.support _ t e y

theorem contained (z : Contained (inside C) X) : Contained (inside C) Y := by
  intro i t j r
  rw [← f.output _ t,← f.physical _ t,← f.transform _ t,← f.grade _ t]
  exact z _ t _ r

theorem reading (a : Span (inside C) e) : X.read e = Y.read e := by
  unfold Info.read
  congr 1
  · exact funext fun _ => f.height _ (a.mem _)
  · exact Matrix.ext fun i j => congrFun (f.grade _ (a.mem i)) _
  exact funext fun i => by rw [f.output _ (a.mem i)]

end Same

end
end FastLDMI.Global.Vault
