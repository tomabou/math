import NR53.RackCosts
import NR53.RackStore

/-! A single update of the labels and both directions of the group index. -/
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

abbrev Filing := Mem ℕ × Register

def refile (a : Filing) (f : ℕ → ℕ) (d : Ids) : Filing :=
  (overWrite a.1 f d,updates true (updates false a.2 a.1 d) f d)

theorem paid_refile {A : I → Filing} (a : Paid F r A T) (d : Paid F r D T)
    (h : Budget T) (v : Budget U) (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => R₀ j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => refile (A i) (R₀ i) (D i)) T := by
  have e : Paid F r (fun i => updates false (A i).2 (A i).1 (D i)) T := by
    apply (a.pair d).seq
    refine paid_updates (R₀:=fun i => (A i).1) false Paid.input.fst.snd Paid.input.snd h v b ?_
    exact (Fixed.left.fst.fst.get Fixed.right).paid _ (fun j => v j.1)
  exact (paid_overWrite a.fst d h v b g).pair (paid_updates true e d h v b g)

theorem editable.refiled (e : editable p₀) (x f : Mem ℕ) (d : Ids) :
    editable (refile (x,p₀) f d).2 :=
  (e.updated false x d).updated true f d

theorem editable.refiled_hit {a : Filing} (e : editable a.2) (f : Mem ℕ) (d : Ids) (k j : ℕ) :
    hit ((refile a f d).2.1 k) j ↔
      hit (a.2.1 k) j ∧ ¬(occurs d j ∧ a.1 j = k) ∨ occurs d j ∧ f j = k := by
  simp only [refile,(e.updated false a.1 d).updates_hit,e.updates_hit,Bool.false_eq_true,↓reduceIte]

/-! The forward and inverse arrays agree on every address, including keys that just became empty. -/
section

structure Grouped (n : ℕ) (a : Filing) : Prop where
  ready : editable a.2
  members : ∀ k j, hit (a.2.1 k) j ↔ j < n ∧ a.1 j = k

variable {a₁ : Filing}
theorem Grouped.refiled (h : Grouped n a₁) (f : Mem ℕ)
    (z : ∀ j, occurs d j → j < n) : Grouped n (refile a₁ f d) := by
  refine ⟨h.ready.refiled _ _ _,fun k j => ?_⟩
  rw [h.ready.refiled_hit,h.members]
  change _ ↔ j < n ∧ overWrite a₁.1 f d j = k
  rw [overWrite_read]
  by_cases q : occurs d j
  · simp [q,z _ q]
  simp [q]

end

end NR53.Reserve.Strand
