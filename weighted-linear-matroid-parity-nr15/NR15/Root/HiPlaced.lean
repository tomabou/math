import NR15.Root.HiGuide
import NR15.Root.HiPassage
import NR15.Laurel.Changed
import NR15.Cedar.Reset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

structure SortedAt (n : ℕ) (s : ℕ) (R : Request F) : Prop where
  size : (refresh R).1.width = n
  high : (refresh R).1.rows = s
  align : Assign (copy R).1.1 (Function.Embedding.refl (Fin n)) (leafBits n R.2.1)

theorem count_rows {d t : ℕ} (a₀ : d ≤ n) (a₁ : t ≤ n)
    (e : ∀ i : Fin n, i.val < d ↔ i.val < t) : d = t := by
  rcases lt_trichotomy d t with h|h|h
  · exact False.elim ((lt_irrefl d) ((e ⟨d,h.trans_le a₁⟩).mpr h))
  · exact h
  exact False.elim ((lt_irrefl t) ((e ⟨t,h.trans_le a₀⟩).mp h))

theorem sorted_at (τ : Reprice.Task (Ordinary.Name p S) n)
    (w' : Placed ν a e (copy R).1 (copy R).2.1 (copy R).2.2)
    (z₀ : d ≤ n) (h' : ∀ i : Fin n, R.2.1.1.2.1 i.val = true ↔ i.val < d) :
    SortedAt n d R := by
  have e₀ := free τ ν
  subst m
  have u := w'.assigned
  have q := order_sort (r:=R.1.size) (w:=R.1.includeAt) u h'
  have e₁ := self q
  subst e
  exact ⟨u.size,count_rows u.bound z₀ (fun i => (u.row i).trans (h' i)),u⟩

theorem SortedAt.transfer (h : SortedAt n d R)
    (b₀ : Cedar.Legal n R.2.2)
    (p₀ : Passage n t R.2.2 I) (s₀ : ∀ k ∈ I, k < t.1) :
    Passage n t (refresh R).1.tape I :=
  p₀.trans (Passage.crop (g:=(refresh R).1.tape) h.align.slots b₀
    (fun _ m => (s₀ _ m).trans_eq p₀.len)) s₀

theorem transition_pass [NeZero n] (b₀ : Archived a α q x θ t)
    (g₀ : Holds A w L J S a d v l x)
    (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
    (h : Initial (proxy x t) n I) :
    Passage n t (transition (revision n r p v l u x,t)).2.1 I := by
  apply Passage.stay (z:=proxy x t) (z':=after (revision n r p v l u x,t))
  exact changed b₀ g₀ c₀ e₀ h
    (fun k _ i _ w => Cedar.unchanged a J i (List.mem_append_left _ w))

end Logbook
end NR15.Root.High
