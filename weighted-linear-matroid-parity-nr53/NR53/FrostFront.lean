import NR53.RackCode

/-! Read only light children if the top child keeps the old representative. Include the representative once in either case. -/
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
variable {b₄ : Filing} {T₄ : I → Filing} {S₄ : I → Reserve.Index} {R₄ : I → Mem (Pile F)}
  {z₄ : Reserve.Index} {q₄ w₄ : Mem ℕ}

def bucketFor (groups : Reserve.Index) (top : Mem ℕ) (light : Reserve.Index) (k : ℕ) :=
  enter (if top k = k then light k else groups k) k

def inspectAt (groups : Reserve.Index) (top : Mem ℕ) (light : Reserve.Index) (d : Ids) :=
  patch Reserve.blank (bucketFor groups top light) d

def inspectMembers (groups : Reserve.Index) (top : Mem ℕ) (light : Reserve.Index) (d : Ids) :=
  Bundle.expand (inspectAt groups top light d) d

theorem inspectAt_read (e : occurs d k) :
    inspectAt Q₀ p₁ z₄ d k = bucketFor Q₀ p₁ z₄ k := by
  rw [inspectAt,patch_read,ite_eq_left e]

theorem fixed_bucketFor {a b : X → Reserve.Index} {t : X → Mem ℕ} {p : X → ℕ}
    (g : Fixed F a) (q : Fixed F t) (l : Fixed F b) (j : Fixed F p) :
    Fixed F (fun x => bucketFor (a x) (t x) (b x) (p x)) :=
  fixed_enter (Fixed.by_test ((q.get j).eq j) (l.get j) (g.get j)) j

end NR53.Reserve.Strand
