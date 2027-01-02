import NR15.Root.DeckTest

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y z w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

variable {u v : Token I F} {X Y : List (Token I F)} {E B : Deck I F}
    {η : ℕ → Finset I}


variable {U₀ : Finset ℕ}

theorem truncate (g : Triangle U₀ V A) (m : P ⊆ U₀)
    (l : ∀ i ∈ R, ∀ j ∈ U₀, j ∉ R → i < j)
    (h : Vanish (U₀ \ R) a) (k : Vanish (U₀ \ R) b) (p : Pair V A a b P) :
    P ⊆ R := by
  intro j y
  by_contra n
  have t : P.Nonempty := ⟨j,y⟩
  have z := P.max'_mem t
  have u : P.max' t ∈ U₀ \ R := mem_sdiff.mpr
    ⟨m z,fun f => (l _ f _ (m y) n).not_ge (le_max' P j y)⟩
  exact (p.touches g m z (fun x w => le_max' P x w)).elim (fun k => k (h _ u))
    (fun v => v (k _ u))

abbrev Trial (I F : Type) := Col F × Col F × Finset I

inductive Run (R V : Finset ℕ) (A : Columns F) (η : ℕ → Finset I) :
    List (Trial I F) → Option (Finset I) → Prop where
  | stop : Run R V A η [] none
  | fail {x : Trial I F} {L : List (Trial I F)} {U : Option (Finset I)}
      (p : ¬∃ P ⊆ R, Pair V A x.1 x.2.1 P) (d : Run R V A η L U) :
      Run R V A η (x::L) U
  | pass {x : Trial I F} {L : List (Trial I F)} {P : Finset ℕ}
      (p : Best R (Pair V A x.1 x.2.1) P) :
      Run R V A η (x::L) (some (support η P ∪ x.2.2))

inductive Protocol (R V : Finset ℕ) (A : Columns F) (D : ℕ → I → F)
    (η : ℕ → Finset I) :
    List (Trial I F) → Cards I (Gate I F) → Prop where
  | nil : Protocol R V A D η [] []
  | head {L : List (Trial I F)} {C : Cards I (Gate I F)} {u : Trial I F}
      {p : Item I (Gate I F)} {B : Deck I F} {U : Finset ℕ}
      (e : StackOK V A D η U B)
      (t : U ⊆ R) (l : ∀ i ∈ U, ∀ j ∈ R, j ∉ U → i < j)
      (a : Links D U u.1 p.1.1) (b : Links D U u.2.1 p.1.2) (y : p.2 = u.2.2)
      (va : Vanish (R \ U) u.1) (vb : Vanish (R \ U) u.2.1)
      (tail : Protocol R V A D η L C) :
      Protocol R V A D η (u::L) (bundle B p ++ C)

variable {J : List (Trial I F)} {C : Cards I (Gate I F)} {u₀ : Option (Finset I)}

theorem Protocol.run (g : Triangle R V A) (s : Protocol R V A D η J C)
    (r : Run R V A η J u₀) : Answer (test (D 0) (D 1)) C u₀ := by
  induction s generalizing u₀ with
  | nil =>
    cases r
    exact fun _ m => False.elim (List.not_mem_nil m)
  | @head L C u p B U e t l a b y va vb tail ih =>
    cases r with
    | fail q v =>
      exact Answer.right (e.failed a b
        (fun ⟨P,m,z⟩ => q ⟨P,m.trans t,z⟩)) (ih v)
    | @pass _ _ P q =>
      have w : Best U (Pair V A u.1 u.2.1) P :=
        ⟨truncate g q.sub l va vb q.ok,q.ok,fun Z m => q.top Z (m.trans t)⟩
      rw [← y]
      exact Answer.left (e.best a b w)

end Net
end NR15.Root.Flag
