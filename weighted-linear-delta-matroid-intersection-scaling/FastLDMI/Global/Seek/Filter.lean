import FastLDMI.Global.Seek.Truth

/-! # Keys of all retained nodes, in the old and new catalogs -/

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


def Retained (D E : Finset V) (T T' : Store V K) (keep : Mask V) :=
  ∀ i k, keep i k ↔
    ∃ A B₁, Member E T A ∧ Member E T' B₁ ∧ Match D A B₁ ∧ B₁.key = (i,k)

theorem run_ok (x : Whole v γ d E T' S) (old : Forest P (inside E) T L)
    (new : Forest Q (inside E) T' M) (store : Stores w E T) :
    Retained D E T T' (run v D w S).val := by
  rw [run_val]
  intro i k
  constructor
  · intro p
    obtain ⟨b,z,rfl,rfl⟩ := out_active p
    obtain ⟨y,m⟩ := x.locate z
    rw [y] at p ⊢
    obtain ⟨A,t,u⟩ := (out_on x old new store m).mp p
    exact ⟨_,_,t,m,u,rfl⟩
  rintro ⟨A,B₁,t,m,u,y⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj y
  exact (out_on x old new store m).mpr ⟨_,t,u⟩

theorem Retained.old (w : Retained D E T T' keep)
    (o : Forest P (inside E) T L) (m : Member E T A) :
    keep A.hub A.scope.card ↔ ∃ B₁, Member E T' B₁ ∧ Match D A B₁ := by
  rw [w]
  constructor
  · rintro ⟨A',B₁,m',z,p,y⟩
    obtain rfl := m'.unique o m (p.key.trans y)
    exact ⟨_,z,p⟩
  rintro ⟨B₁,z,p⟩
  exact ⟨_,_,m,z,p,p.key.symm⟩

theorem Retained.new (w : Retained D E T T' keep)
    (o : Forest Q (inside E) T' L) (m : Member E T' B₁) :
    Suitable D E T keep B₁ := by
  unfold Suitable
  rw [w]
  constructor
  · rintro ⟨A,B',z,m',p,y⟩
    obtain rfl := m'.unique o m y
    exact ⟨_,z,p⟩
  rintro ⟨A,z,p⟩
  exact ⟨_,_,z,m,p,rfl⟩

end
end FastLDMI.Global.Seek
