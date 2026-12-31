import NR53.Embed

/-! A selected set is partitioned into even groups. One linear
condition is allowed in each group. An identically zero condition
also handles groups with no contact with the source. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset Classical
variable {F I G : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype G]

structure Panels (F I G : Type) [Field F] where
  group : I → G
  eqn : G → I → F
  stay : ∀ g i, group i ≠ g → eqn g i = 0

namespace Panels
variable (P : Panels F I G)
abbrev Active := {g : G // P.eqn g ≠ 0}
abbrev Region (g : G) := {i : I // P.group i = g}
def N : Matrix P.Active I F := Matrix.of (fun g => P.eqn g.1)
def EvenGroups := ∀ g, Even (Fintype.card (P.Region g))
def Local (g : G) (x : I → F) :=
  (∀ i, P.group i ≠ g → x i = 0) ∧ P.eqn g ⬝ᵥ x = 0

def proj (g : G) (y : I → F) (i : I) := if P.group i = g then y i else 0

omit [Fintype I] [DecidableEq I] in
theorem sum_proj (y : I → F) : ∑ g, P.proj g y = y := by
  ext i
  simp [Finset.sum_apply,proj]

omit [DecidableEq I] [Fintype G] in
theorem local_proj {y : I → F} (m : P.N *ᵥ y = 0) (g : G) :
    P.Local g (P.proj g y) := by
  refine ⟨fun i e => ite_eq_right e,?_⟩
  by_cases q : P.eqn g = 0
  · rw [q,zero_dotProduct]
  have e : P.eqn g ⬝ᵥ y = 0 := congrFun m ⟨g,q⟩
  rw [← e]
  apply sum_congr rfl
  intro i _
  by_cases h : P.group i = g
  · simp [proj,h]
  · rw [P.stay _ _ h,zero_mul,zero_mul]

omit [Fintype I] [DecidableEq I] [Fintype G] in
theorem restricted_ne (g : P.Active) :
    P.eqn g.1 ∘ (Subtype.val : P.Region g.1 → I) ≠ 0 := by
  intro h
  apply g.2
  ext i
  by_cases p : P.group i = g.1
  · exact congrFun h ⟨i,p⟩
  · exact P.stay _ _ p

variable {A : Matrix I I F}
omit [Fintype G] in
theorem radical (a : Alt A) (even : P.EvenGroups) (g : P.Active) :
    ∃ x, x ≠ 0 ∧ P.Local g.1 x ∧ ∀ y, P.Local g.1 y → x ⬝ᵥ A *ᵥ y = 0 := by
  let j := (Subtype.val : P.Region g.1 → I)
  have m : Function.Injective j := Subtype.val_injective
  obtain ⟨v,u,q,t⟩ := (a.pull j).radical (even g.1) (P.restricted_ne g)
  refine ⟨embed j v,?_,⟨?_,by rw [dot_embed]; exact q⟩,?_⟩
  · intro p
    exact u (funext (fun i => (embed_at m v i).symm.trans (congrFun p _)))
  · intro i b
    exact embed_out (fun k e => b (by rw [e]; exact k.2)) _
  · intro y l
    have e : embed j (y ∘ j) = y :=
      embed_back m _ (fun i b => l.1 _ (fun h => b ⟨i,h⟩ rfl))
    have d := l.2
    rw [← e,dot_embed] at d
    rw [a.skew,← e,embed_pair,t _ d,neg_zero]

end Panels
end NR53.Skew
