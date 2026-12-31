import NR53.DawnPair
import NR53.ReedList

/-! Read the group key at every address of a supplied edit list. -/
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
variable {r₅ : I → Mem ℕ} {m₅ : I → Filing}
variable {b₅ : Filing} {v₅ : I → Filing} {g₅ : I → Log.Book}
  {b₆ : I → Bundle.Directory} {f₅ : Mem ℕ} {r₆ : I → Reserve.Shelf}

def keyList (b : Mem ℕ) (d : Ids) : Ids := (d.1,tab 0 d.1 (fun i => b (d.2 i)))

theorem keyList_seen (b : Mem ℕ) (d : Ids) (k : ℕ) :
    occurs (keyList b d) k ↔ ∃ i, occurs d i ∧ b i = k := by
  constructor
  · rintro ⟨i,q,u⟩
    change i < d.1 at q
    exact ⟨d.2 i,⟨i,q,rfl⟩,(tab_in 0 (fun j => b (d.2 j)) q).symm.trans u⟩
  rintro ⟨i,⟨j,t,rfl⟩,rfl⟩
  exact ⟨j,t,tab_in 0 (fun j => b (d.2 j)) t⟩

theorem paid_keyList (a : Paid F r B T) (d : Paid F r D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => keyList (B i) (D i)) T := by
  apply (a.pair d).seq
  exact Paid.input.snd.fst.pair (Fixed.right.fst.payTab (.num 0)
    (Fixed.left.fst.get (Fixed.left.snd.snd.get Fixed.right)) _ h b)

/-! The affected keys are the old and new labels and the edited addresses themselves. -/
def stamps (a b : Mem ℕ) (d : Ids) := union3 (keyList a d) (keyList b d) d

theorem stamps_seen (a b : Mem ℕ) (d : Ids) (k : ℕ) :
    hit (stamps a b d) k ↔
      ((∃ i, occurs d i ∧ a i = k) ∨ ∃ i, occurs d i ∧ b i = k) ∨ occurs d k := by
  rw [stamps,union3_hit,keyList_seen,keyList_seen]

theorem stamps_le (a b : Mem ℕ) (d : Ids) : (stamps a b d).1.1 ≤ 3*d.1 := by
  apply (union3_bound ..).trans
  change d.1+d.1+d.1 ≤ _
  omega

theorem paid_stamps (a : Paid F r B T) (u : Paid F r C T) (d : Paid F r D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => stamps (B i) (C i) (D i)) T :=
  paid_union3 h (paid_keyList a d h b) (paid_keyList u d h b) d b b b

end NR53.Reserve.Strand
