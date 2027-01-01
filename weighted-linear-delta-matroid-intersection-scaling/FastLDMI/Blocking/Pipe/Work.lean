import FastLDMI.Blocking.Pipe.Footprint

/-! Sharp bound for rank-one DFS split records. Failure terms telescope. Only the final successful request can carry the additional term. -/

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

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

namespace Deck
variable {δ : Deck I X}

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}
variable {F G : Finset X}

theorem Walk.amortized (r : Good A S L δ.H okay step)
    (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (w : Sound A S L δ b₀) (v : okay y₀)
    (a : Vault δ b₀ F U) (n : δ.origins t₀ ⊆ U) :
    t₀.splits + δ.fuel b₁ F U ≤ δ.fuel b₀ F U + spare U ans := by
  induction p generalizing U with
  | done z l =>
    rw [Lane.Tree.splits,zero_add]
    exact (a.fuel w commits).trans (Nat.le_add_right ..)
  | @win b c s t x u i p R tr z l ih =>
    rw [includes,insert_subset_iff,union_subset_iff] at n
    have j := l.smaller r w v (scan_some z).1 n.2.1
    have q := ih w v (a.sub (erase_subset _ _)) j
    have k := a.keep w l.persists (δ.root i)
    have y := card_erase_add_one n.1
    simp only [Lane.Tree.splits,spare,Option.isSome_some,if_true] at q ⊢
    omega
  | @loss b c d s t x u v i p R W tr st z l q ih jh =>
    rw [includes,insert_subset_iff,union_subset_iff] at n
    have m := (scan_some z).1
    have g := l.valid r w v
    obtain ⟨h,e,_⟩ := returned w m l.persists g
    have y := l.smaller r w v m n.2.1
    have k := ih w v (a.sub (erase_subset _ _)) y
    have f := jh h g.state (a.mono (l.persists.chain Persists.link)) n.2.2
    have x := a.spend w n.1 z l g.sound e
    simp only [spare,Option.isSome_none,Bool.false_eq_true,if_false] at k
    rw [Lane.Tree.splits]
    omega

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
