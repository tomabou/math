import NR15.Root.SilentAim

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

def alternative (d : Col F) (k : ℕ) (P Q : Finset ℕ) (i : ℕ) :=
  if d i = 0 then insert i (shell P) else insert i (shell (insert k Q))

def touched (c d : Col F) (k i : ℕ) := k < i ∧ (c i ≠ 0 ∨ d i ≠ 0)

structure Loud (X : Finset ℕ) (A : Columns F) (c d : Col F) (k : ℕ)
    (Z Z' : Finset ℕ) (L : Log F) : Prop where
  aim : Aim X c d k
  present : Present (normal X) d
  log : ∃ P Q, Chain X A d P ∧ Chain X A (A k) Q ∧
    Sweep F (touched c d k) (alternative d k P Q) Z Z' L

variable (s : Scene R V X Y A) (m : Y = keep Z A) (w₀ : Loud X A c d k Z Z' L)
include s m w₀

theorem Loud.won (v : award A L = some U₀) : Best R (Pair V A c d) U₀ := by
  obtain ⟨P,Q,p,q,y⟩ := w₀.log
  obtain ⟨i,n,⟨l,t⟩,g,rfl⟩ := y.some m v
  have u : ∀ j ∈ Y, i < j → c j = 0 ∧ d j = 0 := by
    intro j h a
    by_contra! w
    exact g _ h a ⟨l.trans a,by tauto⟩
  unfold alternative
  split
  next h =>
    exact w₀.aim.impulse s w₀.present u n l (t.resolve_right (by simp [h])) h p
  next h => exact w₀.aim.pulse s w₀.present u n l h q

theorem Loud.failed (v : award A L = none) :
    Y = keep Z' A ∧ Ends R c d k ∧ k ∈ X ∧ c k ≠ 0 ∧ d k = 0 := by
  obtain ⟨P,Q,p,q,y⟩ := w₀.log
  obtain ⟨t,l⟩ := y.none m v
  exact ⟨t,w₀.aim.last s w₀.present (fun _ v i => by
    by_contra! d
    exact l _ v ⟨i,by tauto⟩),w₀.aim.touched w₀.present,w₀.aim.top.2.1,
    w₀.aim.zero _ w₀.aim.top.1 le_rfl⟩

theorem Loud.first (v : award A L = none)
    (w : Best R (Pair V A (A k) d) P) :
    Best R (Pair V A c d) (insert k P) ∧ k ∉ P := by
  obtain ⟨_,e,h,n,z⟩ := w₀.failed s m v
  have u := s.left h
  exact ⟨e.best s.open_.dag u (s.open_.sub u) n z w,
    (w.ok.below s.open_.dag w.sub (e.lower s.open_.dag u z)).notMem⟩

end Symbol
end NR15.Root.Flag
