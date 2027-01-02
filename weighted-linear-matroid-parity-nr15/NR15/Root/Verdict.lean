import NR15.Root.LoudAim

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

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

structure Verdict (R V X Y N : Finset ℕ) (A : Columns F) (i j : ℕ)
    (Z : Finset ℕ) (v : ℕ → ℕ) (L : Log F) : Prop where
  won : ∀ {P}, award A L = some P → Best R (Pair V A (A i) (A j)) P
  lost : award A L = none → Y = keep Z A ∧ Registry R V X Y N A v ∧ v i = v j

variable (t₀ : Registry R V X Y N A u) (d₀ : Y = keep Z A)

theorem Verdict.swap (q : Verdict R V X Y N A i j Z v L) :
    Verdict R V X Y N A j i Z v L :=
  ⟨fun y => (q.won y).swap,fun y => by
    obtain ⟨m,r,e⟩ := q.lost y
    exact ⟨m,r,e.symm⟩⟩

include t₀

theorem Registry.recover (m : i ∈ N) (n : j ∈ N) (g : Replay X A (u i) i P)
    (h : Replay X A (u j) j Q)
    (win : ∀ {T}, award A L = some T →
      Best R (Pair V A (Symbol.trim X u A (u i) (u j)) (A (u j))) T)
    (lose : award A L = none →
      Y = keep Z' A ∧ Registry R V X Y N A v ∧ v i = v j) :
    Verdict R V X Y N A i j Z' v (raises (Q ∪ P) L) := by
  constructor
  · intro T w
    rw [award_raise] at w
    obtain ⟨S,p,rfl⟩ := Option.map_eq_some_iff.mp w
    rw [← union_assoc]
    exact (t₀.expose m n g h (win p)).1
  intro t
  rw [award_raise,Option.map_eq_none_iff] at t
  exact lose t

include d₀
theorem Registry.identical (e : u i = u j) :
    Verdict R V X Y N A i j Z u [] :=
  ⟨fun q => False.elim (by contradiction),fun _ => ⟨d₀,t₀,e⟩⟩

theorem Registry.silent (m : i ∈ N) (n : j ∈ N) (q : u j < u i)
    (g : Replay X A (u i) i P) (h : Replay X A (u j) j Q)
    (p : Silent X A (A (u j)) (Symbol.trim X u A (u i) (u j) - r • A (u j)) t Z Z' L) :
    Verdict R V X Y N A i j Z' (absorb u (u i) (u j)) (raises (Q ∪ P) L) := by
  apply t₀.recover m n g h
  · exact fun y => (p.won t₀.board d₀ y).unsub.swap
  intro y
  obtain ⟨d,f⟩ := p.failed t₀.board d₀ y
  refine ⟨d,t₀.attach q (Chief.leader t₀.toHeads n) ⟨r,?_⟩,by simp [absorb,q.ne]⟩
  intro k l b
  exact sub_eq_zero.mp (by simpa [outside b] using f k l)

end Symbol
end NR15.Root.Flag
