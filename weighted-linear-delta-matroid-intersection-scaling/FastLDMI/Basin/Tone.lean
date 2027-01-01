import FastLDMI.Basin.Extend

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}


open Shield

variable {Q : V → ℤ}

def Scoped (s : Finset V) (Q : V → ℤ) (x : V → K) := Supp s x ∧ Mono s Q x

def Uniform {I : Type} (s : Finset V) (Q : V → ℤ) (v : I → V → K) (C : Board I K) :=
  ∃ price, Coherent C price ∧ (∀ i, Fiber s Q (price i) (v i)) ∧ (∀ i, Supp s (v i))

section
omit [DecidableEq K]

theorem unit (m : p ∈ s) : Scoped s Q (Star.unitVec K p) := by
  refine ⟨unit_supp _ m,?_⟩
  intro i _ u j _ v
  by_cases y : i = p
  · by_cases z : j = p
    · rw [y,z]
    exact (v (by simp [z])).elim
  exact (u (by simp [y])).elim

theorem palette {I : Type} {v : I → V → K} {C : Board I K} (y : Colors B univ Q)
    (x : Mono s Q f) (g : ∀ i, Scoped s Q (v i))
    (e : ∀ i, C.1 i = f ⬝ᵥ v i)
    (p : I → V) (k : ∀ i j, C.2 i j ≠ 0 → B (p j) ⬝ᵥ v i ≠ 0) :
    Uniform s Q v C := by
  choose q b t using (fun i => grade_exists (g i).2 (g i).1 Subset.rfl)
  have join (r : V → K) (n : Mono s Q r) i j (u : r ⬝ᵥ v i ≠ 0) (w : r ⬝ᵥ v j ≠ 0) :
      q i = q j := by
    obtain ⟨x,b₁,d,a⟩ := Loom.contact (b i) (t i) u
    obtain ⟨x',c₁,d',a'⟩ := Loom.contact (b j) (t j) w
    exact a.symm.trans ((n _ b₁ d _ c₁ d').trans a')
  refine ⟨q,⟨?_,?_⟩,b,t⟩
  · intro i j m n
    rw [e] at m n
    exact join f x i j m n
  intro i j l m n
  refine join (B (p l)) ?_ i j (k i l m) (k j l n)
  intro i _ a j _ b
  have c := y _ (mem_univ _) _ (mem_univ _) a
  have d := y _ (mem_univ _) _ (mem_univ _) b
  omega

theorem linear {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {C : Board I K} {r : Term I K}
    (u : Uniform s Q v C) (e : ∀ q, Coherent C q → ∃ z, Uses q z r) :
    Scoped s Q (TF.linear v r) := by
  obtain ⟨q,g,n,t⟩ := u
  obtain ⟨_,d⟩ := e q g
  refine ⟨?_,(d.linear n).mono⟩
  clear d e
  induction r with
  | read i => exact t _
  | mix _ _ _ _ y z =>
    intro i u
    simp [TF.linear,y i u,z i u]

end


end
end FastLDMI.Basin
