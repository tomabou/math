import NR15.Root.DraftAccount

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

def Agree (R : Finset ℕ) (a b : Col F) := ∀ k ∈ R, a k = b k

theorem Agree.restrict (h : Agree R a b) (p : Q ⊆ R) : Agree Q a b :=
  fun _ m => h _ (p m)
theorem Agree.symm (h : Agree R a b) : Agree R b a := fun _ m => (h _ m).symm
theorem Agree.sub (u : Agree R a c) (v : Agree R b d) (r : F) :
    Agree R (a - r • b) (c - r • d) := by
  intro i m
  simp [u i m,v i m]

theorem Agree.peak (h : Agree R a b) (q : Peak R a i) : Peak R b i :=
  ⟨q.1,fun e => q.2.1 ((h _ q.1).trans e),fun _ m t => (h _ m).symm.trans (q.2.2 _ m t)⟩
theorem Agree.present (h : Agree R a b) (p : Present R a) : Present R b :=
  p.imp fun _ m => ⟨m.1,fun e => m.2 ((h _ m.1).trans e)⟩
theorem Agree.vanish (h : Agree R a b) (p : Vanish R a) : Vanish R b :=
  fun _ m => (h _ m).symm.trans (p _ m)

theorem Aim.move (t : Aim X a b k) (l : Agree (normal X) a c)
    (m : Agree (normal X) b d) : Aim X c d k :=
  ⟨l.peak t.top,fun _ v w => (m _ v).symm.trans (t.zero _ v w)⟩

def Copy (X : Finset ℕ) (A B : Columns F) := ∀ i ∈ X, Agree X (A i) (B i)

theorem Replay.cast (v : Replay X A i j P) (u : Copy X A B)
    (h : Agree X (A j) (B j)) : Replay X B i j P := by
  induction v with
  | endAt z => exact .endAt fun _ m t => (h _ m).symm.trans (z _ m t)
  | more t l _ ih => exact .more (h.peak t) l (ih (u _ t.1))

theorem chain_cast (v : Chain X A a P) (u : Copy X A B)
    (h : Agree X a b) : Chain X B b P := by
  induction v generalizing b with
  | done z => exact .done (h.vanish z)
  | step m q l _ ih =>
    exact .step m (fun e => q ((h _ m).trans e))
      (fun _ y t => (h _ y).symm.trans (l _ y t)) (ih (u _ m))

theorem Sweep.cast {q : ℕ → Prop} {v : ℕ → Finset ℕ}
    (g : Sweep F p out Z Z' L)
    (r : ∀ i ∈ Z, p i ↔ q i) (d : ∀ i ∈ Z, out i = v i) :
    Sweep F q v Z Z' L := by
  induction g with
  | stop z => exact .stop fun _ m a => z _ m ((r _ m).mpr a)
  | fire m h t rest ih =>
    rw [d _ m]
    exact .fire m ((r _ m).mp h) (fun _ y e a => t _ y e ((r _ y).mpr a))
      (ih (fun _ z => r _ (mem_erase.mp z).2) (fun _ z => d _ (mem_erase.mp z).2))

end Symbol
end NR15.Root.Flag
