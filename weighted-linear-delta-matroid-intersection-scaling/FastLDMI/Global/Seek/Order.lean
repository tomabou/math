import FastLDMI.Global.Seek.Children

/-! # Bottom-up order of script execution -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def Enough (A : Node V K) (S : Script V W K) :=
  match A.tree with
  | .point | .pair .. => True
  | .fork _ _ x a =>
    ∀ i ∈ sons A.scope x.m, ∃ b ∈ S, b.toNode = family A.scope x.m x.q a i

inductive Ordered : Script V W K → Prop
  | nil : Ordered []
  | cons {b S} (kids : Enough b.toNode S) (rest : Ordered S) : Ordered (b::S)

theorem Ordered.append {S' : Script V W K} (h : Ordered S) (z : Ordered S') :
    Ordered (S ++ S') := by
  induction h with
  | nil => exact z
  | cons kids _ ih =>
    refine .cons ?_ ih
    unfold Enough at kids ⊢
    split at * <;> try trivial
    intro i y
    obtain ⟨b,k,r⟩ := kids i y
    exact ⟨_,List.mem_append_left _ k,r⟩

theorem Ordered.flat (e : ∀ i ∈ s, Ordered (z i)) : Ordered (s.flatMap z) := by
  induction s with
  | nil => exact .nil
  | cons i s ih =>
    exact (e _ List.mem_cons_self).append (ih fun _ t => e _ (List.mem_cons_of_mem i t))

theorem outline_order (a : Outline v γ d u A S) : Ordered S := by
  induction a with
  | point | pair => exact .cons trivial .nil
  | fork h w p f kids ih =>
    refine .cons ?_ (.flat fun i y => ih i (by rw [← f.1.2];exact List.mem_toFinset.mpr y))
    simp only [Enough,Manual.parent]
    intro i z
    obtain ⟨b,g,y⟩ := (kids i z).head
    exact ⟨b,List.mem_flatMap.mpr ⟨i,List.mem_toFinset.mp (f.1.2.symm ▸ z),g⟩,y⟩

theorem script_order (w : Whole v γ d C T S) : Ordered S := by
  obtain ⟨l,z,t,y,rfl⟩ := w.layout
  exact .flat fun i g => outline_order (y i (by rw [← t.2];exact List.mem_toFinset.mpr g))

theorem Enough.certify (t : Enough A S)
    (g : ∀ b ∈ S, Suitable D E T keep b.toNode) :
    Certified D E T keep A := by
  cases e : A.tree <;> simp only [Certified,Enough,e] at t ⊢ <;> try trivial
  intro i r
  obtain ⟨b,u,t⟩ := t i r
  exact t ▸ g b u

end
end FastLDMI.Global.Seek
