import NR15.Flag.PaleToken

/-! Numerical layout for the two slots of each new pair,
followed by the old arm list without changing its order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR15.Root Finset NR15.Run
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {e : I → ℕ} {i j k : I}

namespace Slots
variable {m n : ℕ} (π : I ≃ Fin m) (x y : I → Option (Fin n))

def head (q : I) : Fin (2*m+n) := ⟨2*(π q).val,by omega⟩
def next (q : I) : Fin (2*m+n) := ⟨2*(π q).val+1,by omega⟩
def tail (m : ℕ) (i : Fin n) : Fin (2*m+n) := ⟨2*m+i.val,by omega⟩

def source (i : Fin (2*m+n)) : Option I × Option (Fin n) :=
  if t : i.val < 2*m then
    let q := π.symm ⟨i.val / 2,by omega⟩
    (some q,if i.val % 2 = 0 then x q else y q)
  else
    (none,some ⟨i.val-2*m,by omega⟩)

theorem start (q : I) : source π x y (head π q) = (some q,x q) := by
  rw [source,dite_eq_left (show (head (n:=n) π q).val < 2*m from by simp [head])]
  simp [head]

theorem second (q : I) : source π x y (next π q) = (some q,y q) := by
  have b : (next (n:=n) π q).val < 2*m := by simp only [next];omega
  rw [source,dite_eq_left b]
  have e : π.symm ⟨(next (n:=n) π q).val / 2,by omega⟩ = q :=
    π.injective (by rw [π.apply_symm_apply];exact Fin.ext (by simp only [next];omega))
  have z : (next (n:=n) π q).val % 2 ≠ 0 := by simp only [next];omega
  simp [e,z]

theorem last (i : Fin n) : source π x y (tail m i) = (none,some i) := by
  simp [tail,source]


theorem all (i : Fin (2*m+n)) :
    (∃ j, i = tail m j) ∨ ∃ q, i = head π q ∨ i = next π q := by
  by_cases h : i.val < 2*m
  · let q := π.symm ⟨i.val/2,by omega⟩
    have t : (π q).val = i.val/2 := by simp [q]
    refine Or.inr ⟨q,?_⟩
    by_cases z : i.val = 2 * (π q).val
    · exact Or.inl (Fin.ext z)
    exact Or.inr (Fin.ext (show i.val = 2*(π q).val+1 by omega))
  exact Or.inl ⟨⟨i.val-2*m,by omega⟩,Fin.ext (by dsimp [tail];omega)⟩

def score (π : I ≃ Fin m) : Option I → ℕ
  | none => 0
  | some q => m - (π q).val

theorem injective : Function.Injective (score π) := by
  rintro (_|i) (_|j) e
  · rfl
  · simp only [score] at e;omega
  · simp only [score] at e;omega
  simp only [score] at e
  exact congrArg some (π.injective (Fin.ext (by omega)))

theorem goes (i j : Fin (2*m+n)) (h : score π (source π x y i).1 <
    score π (source π x y j).1) : j < i := by
  rcases all π i with ⟨i,rfl⟩ | ⟨i,rfl|rfl⟩ <;>
    rcases all π j with ⟨j,rfl⟩ | ⟨j,rfl|rfl⟩ <;>
    simp only [start,second,last,score] at h <;> simp only [head,next,tail,Fin.mk_lt_mk] <;> omega
end Slots
end NR15.Flag.Ordered.Pale
