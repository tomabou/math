import NR53.RackShift
import NR53.BriarLabel

/-! Apply a sparse dictionary of changed labels using constant-time target lookups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}
variable {file : Reserve.Shelf} {loc : Mem ℕ} {u v t₁ K₀ K₁ : ℕ} {Q₀ : Reserve.Index}
open Reserve.Bundle Classical
variable {T₀ : I → Register} {R₀ : I → ℕ → ℕ} {p₀ : Register} {p₁ : Mem ℕ} {k₀ : ℕ}

def mergeFiles (a : Filing) (q : Routes) (d : Ids) :=
  refile a (host a.1 q) d

theorem paid_mergeFiles {A : I → Filing} {Z₀ : I → Routes} (a : Paid F r A T)
    (q : Paid F r Z₀ T) (d : Paid F r D T) (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => mergeFiles (A i) (Z₀ i) (D i)) T := by
  apply (a.pair (q.pair d)).seq
  apply paid_refile (R₀:=fun i => host (A i).1 (Z₀ i)) (D:=D)
    (U:=fun _ => 1) Paid.input.fst Paid.input.snd.snd h (fun _ => le_rfl)
    (fun i => by rw [mul_one];exact b i)
  exact (fixed_host Fixed.left.fst.fst Fixed.left.snd.fst Fixed.right).paid _ (fun _ => le_rfl)

end NR53.Reserve.Strand
