import FastLDMI.Blocking.Pipe.Advance

/-! The stage only needs one stored earlier representative per requested group. A scan over the live name range suffices. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}
omit [Fintype I]

def Public (H : Finset I) (Z : Finset X) (b : Memo X I K) :=
  ∀ a ∈ Z, a ∈ b.used ∧ Blank H (b.val a)

def Offered (b : Memo X I K) (Z : Finset X) (x : I → K) : Option X → Prop
  | none => True
  | some a => a ∈ Z ∧ b.val a = x

omit [LinearOrder X] in
theorem Public.mono (q : Public H Z b₀) (p : Persists b₀ b₁) :
    Public H Z b₁ := by
  intro a v
  obtain ⟨e,t⟩ := q a v
  exact ⟨p.sub e,by rw [(p.value _ e).2];exact t⟩

omit [LinearOrder I] [LinearOrder X] in
theorem Offered.mono (q : Public H Z b₀) (u : Offered b₀ Z x tag)
    (p : Persists b₀ b₁) : Offered b₁ Z x tag := by
  cases tag with
  | none => trivial
  | some a => exact ⟨u.1,((p.value _ (q a u.1).1).2).trans u.2⟩

def find (d : Arms.Dag.Order X) (Z : Finset X) (b : Memo X I K) (a : X) :=
  d.peak (Z.filter fun c => b.key c = b.key a)

def select (d : Arms.Dag.Order X) (Z : Finset X) (b : Memo X I K) (a : X) :=
  (find d Z b a).getD a

omit [LinearOrder I] in
theorem picked (q : Public H Z b₀) (m : a₁ ∈ b₀.used) :
    select d Z b₀ a₁ ∈ b₀.used ∧ b₀.key (select d Z b₀ a₁) = b₀.key a₁ ∧
      Offered b₀ Z (b₀.val (select d Z b₀ a₁)) (find d Z b₀ a₁) := by
  have r := d.peak_max (Z.filter fun c => b₀.key c = b₀.key a₁)
  unfold select
  cases e : find d Z b₀ a₁ with
  | none => exact ⟨m,rfl,trivial⟩
  | some a =>
    unfold find at e
    rw [e] at r
    obtain ⟨u,v⟩ := mem_filter.mp r.1
    exact ⟨(q _ u).1,v,u,rfl⟩

omit [LinearOrder I] [Field K] in
theorem find_empty (v : find d Z b₀ a₁ = none) :
    ∀ a ∈ Z, b₀.key a ≠ b₀.key a₁ := by
  have r := d.peak_max (Z.filter fun c => b₀.key c = b₀.key a₁)
  unfold find at v
  rw [v] at r
  intro a m e
  have n : a ∈ Z.filter (fun c => b₀.key c = b₀.key a₁) := mem_filter.mpr ⟨m,e⟩
  rw [show _ = (∅ : Finset X) from r] at n
  exact notMem_empty _ n

end Memo
end
end FastLDMI.Blocking.Route.Pipe
