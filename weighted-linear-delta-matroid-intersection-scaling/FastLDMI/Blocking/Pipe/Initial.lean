import FastLDMI.Blocking.Pipe.Budget

/-! A naked two-port request has no pre-existing debts. The pivot at its root is paid by the request itself. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

def pivoting (x y : I → K) (k : I) : I → K := if y k = 0 then x else y

def waiting (x y : I → K) (k : I) : I → K := if y k = 0 then y else x

def start (T : Finset I) (φ : I → I) (x y : I → K) (k : I) : Lane I K :=
  ⟨∅,later (pivoting x y k) (waiting x y k) k,fiber T φ k,φ k⟩

def follow (U : Finset I) (x y : I → K) (k : I) : Lane I K :=
  ⟨∅,pivoting x y k,U,pin U k⟩

theorem start_seats : (start T φ x y k).Seats = fiber T φ k := by
  simp [Seats,start]

theorem follow_seats : (follow U x y k).Seats = U := by
  simp [Seats,follow]

inductive Ask (o : Arms.Dag.Order I) (T H : Finset I) (φ : I → I) (B : I → I → K)
    (x y : I → K) : Tree I → Finset I → Prop where
  | done : probe o H x y = none → Ask o T H φ B x y .leaf ∅
  | fork {k t₁ t₂ U V} :
      probe o H x y = some k →
      Search o T H φ B (start T φ x y k) t₁ U →
      Search o T H φ B (follow U x y k) t₂ V →
      Ask o T H φ B x y (.fork k t₁ t₂) V

def Tree.extra (t : Tree I) := t.splits - 1

theorem Ask.deterministic (U V : Finset I) (p : Ask o T H φ B x y t₁ U)
    (q : Ask o T H φ B x y t₂ V) : t₁ = t₂ ∧ U = V := by
  cases p with
  | done z =>
      cases q with
      | done => exact ⟨rfl,rfl⟩
      | fork w => simp [z] at w
  | @fork i t u P Q z a b =>
      cases q with
      | done w => simp [z] at w
      | @fork j r s R W w c d =>
        obtain rfl := Option.some.inj (z.symm.trans w)
        obtain ⟨rfl,rfl⟩ := a.unique c
        obtain ⟨rfl,rfl⟩ := b.unique d
        exact ⟨rfl,rfl⟩

end Lane
end
end FastLDMI.Blocking.Route.Pipe
