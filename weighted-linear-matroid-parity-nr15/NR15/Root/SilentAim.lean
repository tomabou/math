import NR15.Root.OrderedSweep

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

def directOut (P : Finset ℕ) (i : ℕ) := shell P ∪ {i}

structure Silent (X : Finset ℕ) (A : Columns F) (c d : Col F) (t : Tag F)
    (Z Z' : Finset ℕ) (L : Log F) : Prop where
  present : Present (normal X) c
  zero : Vanish (normal X) d
  expression : value A t = d 1
  log : ∃ P E, Chain X A c P ∧ Sweep F (fun i => d i ≠ 0) (directOut P) Z Z' E ∧
    L = E ++ [(t,shell P)]

variable (s : Scene R V X Y A) (m : Y = keep Z A) (w₀ : Silent X A c d t Z Z' L)
include s m w₀

theorem Silent.won (v : award A L = some Q) : Best R (Pair V A c d) Q := by
  obtain ⟨P,E,p,y,rfl⟩ := w₀.log
  cases h : award A E with
  | none =>
    rw [award_right h,award_step,w₀.expression] at v
    split at v
    · contradiction
    next l =>
      obtain rfl := Option.some.inj v
      have z : Vanish Y d := fun j n => Classical.byContradiction ((y.none m h).2 _ n)
      simpa using s.special w₀.present ⟨_,s.second,l⟩ w₀.zero p (.done z)
  | some U =>
    rw [award_left h,Option.some.injEq] at v
    subst U
    obtain ⟨i,n,k,g,rfl⟩ := y.some m h
    have u := s.right n
    have e : Vanish Y (A i) :=
      fun _ t => s.lone _ n _ (s.open_.sub (s.right t)) (s.lt (s.right t)).ne'
    exact s.special w₀.present ⟨_,s.open_.sub u,k⟩ w₀.zero p
      (.step n k (fun _ q a => Classical.byContradiction (g _ q a)) (.done e))

theorem Silent.failed (v : award A L = none) :
    Y = keep Z' A ∧ Vanish R d := by
  obtain ⟨P,E,p,y,rfl⟩ := w₀.log
  have z : award A E = none := by
    cases h : award A E with
    | none => rfl
    | some U => rw [award_left h] at v; contradiction
  obtain ⟨b,n⟩ := y.none m z
  rw [award_right z,award_step,w₀.expression] at v
  have g : d 1 = 0 := by split at v <;> first | assumption | contradiction
  refine ⟨b,?_⟩
  intro i t
  by_cases q : i ∈ Y
  · exact Classical.byContradiction (n _ q)
  by_cases u : i = 1
  · rwa [u]
  exact w₀.zero _ (s.region t q u)

end Symbol
end NR15.Root.Flag
