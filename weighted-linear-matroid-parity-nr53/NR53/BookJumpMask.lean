import NR53.BookJump
import NR53.RecoverBypass

/-! The chosen depth belongs to a nonzero component. On its entire subtree the original test and the masked test have identical values. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

open Wedge Wedge.Recover
variable {N p : ℕ} {j i : Fin N} {M L : Set (Fin N)}
  {π σ ρ : Fin N → ℤ} {w b : ℤ} {v : Fin N → F} {d : F}
  {A B : Tagged F (Fin N) (Fin p)} {U : Finset (Fin p)}
def prefixAxes (a : Argument F) (M : Set (Fin N)) (i : Fin N) :=
  {k | k ∈ M ∧ (selector a k.val).1 ≤ (selector a i.val).1}

variable (s : dispatch a = true) (e : len a = N)
  (q : Query π σ j M w b (atN N a.2))
include s e q

theorem first_layer :
    ∃ i : Fin N, i ∈ M ∧ i ≠ j ∧
    route a = mapped a (selector a i.val) ∧ atN N (route a).2 ≠ 0 ∧
    (∀ k ∉ prefixAxes a M i, atN N (route a).2 k = 0) ∧
    (∀ k ∈ prefixAxes a M i, atN N a.2 k = atN N (route a).2 k) := by
  obtain ⟨k,r⟩ := Function.ne_iff.mp q.nonzero
  obtain ⟨v,t,_⟩ := entry (a:=a) (i:=k.val) (by rw [e];exact k.isLt) r
  let i : Fin N := ⟨earliest a,v.trans_eq e⟩
  obtain ⟨u,m,_⟩ := q.supported i t
  refine ⟨i,u,m,route_on s,?_⟩
  rw [route_on s]
  change atN N (mask a (selector a i.val).1) ≠ 0 ∧ _ ∧ _
  have k (y : Fin N) (h : a.2 y.val ≠ 0) :
      (selector a i.val).1 ≤ (selector a y.val).1 :=
    (entry (a:=a) (by rw [e];exact y.isLt) h).2.2
  have g (y : Fin N) : atN N (mask a (selector a i.val).1) y =
      if (selector a y.val).1 = (selector a i.val).1 then a.2 y.val else 0 := by
    rw [atN,mask,tab_in _ _ (show y.val < len a by rw [e];exact y.isLt)]
  refine ⟨fun h => t ?_,?_,?_⟩
  · have v := congrFun h i
    rw [g,ite_eq_left rfl] at v; exact v
  · intro y l
    change atN N (mask a (selector a i.val).1) y = 0
    rw [g]
    split
    · exact by_contra (fun p => l ⟨(q.supported y p).1,le_of_eq (by assumption)⟩)
    · rfl
  · intro y l
    change a.2 y.val = atN N (mask a (selector a i.val).1) y
    rw [g]
    by_cases h : a.2 y.val = 0
    · simp [h]
    rw [ite_eq_left (l.2.antisymm (k _ h))]

end Book
end NR53.Recovery
