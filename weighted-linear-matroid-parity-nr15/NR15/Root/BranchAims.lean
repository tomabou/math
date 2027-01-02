import NR15.Root.JoinAims

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h₀ : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

variable {Z₁ : Finset ℕ}
variable (t₀ : Registry R V X Y N A u) (d₀ : Y = keep Z A)
    (m : i ∈ N) (n : j ∈ N) (g : Replay X A (u i) i P) (h : Replay X A (u j) j Q)
include t₀ d₀ m n g h

theorem Registry.straight (q : Coarsens N u w)
    (f : Loud X A (Symbol.trim X u A (u i) (u j)) (A (u j)) k Z Z₀ L)
    (x : Y = keep Z₀ A → Verdict R V X Y N A k (u j) Z₁ v M)
    (y : Registry R V X Y N A v → Y = keep Z₁ A →
      Verdict R V X Y N A (u i) (u j) Z' w H₀) :
    Verdict R V X Y N A i j Z' w (raises (Q ∪ P) (forkLog k L M H₀)) := by
  apply t₀.recover m n g h
  · intro T e
    apply f.outcome t₀.board d₀ _ _ e
    · exact fun a => (x a).won
    intro a b T z
    obtain ⟨l,r,_⟩ := (x a).lost b
    exact t₀.trim (Chief.leader t₀.toHeads n) ((y r l).won z)
  intro e
  obtain ⟨a,b,c⟩ := f.pending t₀.board d₀ e
  obtain ⟨l,r,_⟩ := (x a).lost b
  obtain ⟨l,r,z⟩ := (y r l).lost c
  rw [q.apply t₀.toHeads m,q.apply t₀.toHeads n] at z
  exact ⟨l,r,z⟩

theorem Registry.shift (q : Coarsens N u w)
    (e : w (u i) = u i) (b : w (u j) < u i)
    (o : l ∈ N)
    (f : Loud X A (A (u j)) (Symbol.trim X u A (u i) (u j) - r • A (u j)) k Z Z₀ L)
    (c : Y = keep Z₀ A → ∀ t ∈ R, A l t = Symbol.trim X u A (u i) (u j) t - r * A (u j) t)
    (x : Y = keep Z₀ A → Verdict R V X Y N A k l Z₁ v M)
    (y : Registry R V X Y N A v → Y = keep Z₁ A →
      Verdict R V X Y N A (u j) l Z' w H₀) :
    Verdict R V X Y N A i j Z' (absorb w (u i) (w (u j)))
      (raises (Q ∪ P) (forkLog k L M H₀)) := by
  apply t₀.recover m n g h
  · intro T z
    apply Best.swap
    apply Best.unsub (t:=r)
    apply f.outcome t₀.board d₀ _ _ z
    · intro a W h
      exact transfer ((x a).won h) (fun _ m => (c a _ m).symm)
    intro a b T z
    obtain ⟨l,r,_⟩ := (x a).lost b
    exact transfer ((y r l).won z) (fun _ m => (c a _ m).symm)
  intro z
  obtain ⟨a,b',d⟩ := f.pending t₀.board d₀ z
  obtain ⟨l₁,r₁,_⟩ := (x a).lost b'
  obtain ⟨l₂,r₂,u₁⟩ := (y r₁ l₁).lost d
  refine ⟨l₂,r₂.attach_after (t₀.mem _ n) (b.trans_eq e.symm) e (u:=u)
    (fun _ m g => q _ (t₀.transit m) _ (t₀.mem _ n) g)
    ⟨_,o,u₁.symm,r,fun _ m p => by rw [c a _ m,outside p]⟩,?_⟩
  have a₀ := (q.apply t₀.toHeads m).symm.trans e
  rw [absorb,absorb,a₀,← q.apply t₀.toHeads n]
  simp [b.ne]

end Symbol
end NR15.Root.Flag
