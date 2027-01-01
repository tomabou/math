import FastLDMI.Global.Seek.Run

/-! # Child certificates turn the bit computation into full subtree agreement -/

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


def Suitable (D E : Finset V) (T : Store V K) (keep : Mask V) (A : Node V K) :=
  keep A.hub A.scope.card ↔ ∃ O, Member E T O ∧ Match D O A

def Certified (D E : Finset V) (T : Store V K) (keep : Mask V) (A : Node V K) :=
  match A.tree with
  | .point | .pair .. => True
  | .fork _ _ x a =>
    ∀ i ∈ sons A.scope x.m, Suitable D E T keep (family A.scope x.m x.q a i)

theorem kids_ok (z : Forest P (inside E) T L)
    (m : Member E T A) (t : Select D keep A B₁)
    (f : Certified D E T keep B₁) : Match D A B₁ := by
  cases t with
  | point s => exact .point s
  | pair s p => exact .pair s p
  | @fork C h q r l φ ψ x y a a' e w g =>
    refine .fork e w ?_
    intro i h
    simp only [Certified] at f
    obtain ⟨O,b,u⟩ := (f i h).mp (g _ h)
    have v := member_child m ((Clay.groups w) ▸ h)
    have t : O.key = (family C x.m x.q a i).key := by rw [u.key];simp [Node.key,family,Clay.parts w]
    exact (b.unique z v t) ▸ u

theorem accept (m : Member E T A) (t : Match D A B₁)
    (f : Certified D E T keep B₁) : Select D keep A B₁ := by
  cases t with
  | point s => exact .point s
  | pair s p => exact .pair s p
  | @fork C h q r l φ ψ x y a a' e w g =>
    refine .fork e w ?_
    intro i h
    simp only [Certified] at f
    exact (f _ h).mpr ⟨_,member_child m ((Clay.groups w) ▸ h),g _ h⟩

theorem step_valid (a : Form v γ d Q b)
    (o : Forest P (inside E) T L) (x : Stores w E T)
    (c : Certified D E T keep b.toNode) : Suitable D E T (step v D w b keep).val b.toNode := by
  unfold Suitable
  rw [step,bind_val,bind_val,bind_val,ref_val,ref_val,record_val,a.size,Slate.same,
    query_val a o x]
  exact exists_congr fun O => and_congr_right fun m => ⟨fun t => kids_ok o m t c,fun t => accept m t c⟩

end
end FastLDMI.Global.Seek
