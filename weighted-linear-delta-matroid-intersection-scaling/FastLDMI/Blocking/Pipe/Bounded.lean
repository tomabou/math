import FastLDMI.Blocking.Pipe.Reserve

/-! Fresh tickets held by a caller cannot be spent by a descendant. Its ordinary column is strictly upper triangular on the suffix. -/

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

theorem Sound.first (w : Sound A S L δ b₀) (m : i ∈ δ.H) :
    Earlier δ (δ.value b₀ i) (δ.root i) := by
  intro j n t
  have e := (w.choice m).2.2
  cases l : δ.proxy b₀ i with
  | none =>
    have r : δ.which b₀ i = δ.ord (δ.root i) := by
      change (δ.proxy b₀ i).getD _ = _
      rw [l];rfl
    have y := w.diag.roots _ (w.diag.later m)
    rw [value,r,(w.names.ordinary _ y.1).2] at t
    exact lt_of_not_ge fun q => t (w.live.upper _ _ q)
  | some a =>
    rw [l] at e
    exact (t (e.2 ▸ (w.earlier _ e.1).2 _ n)).elim

theorem Walk.scope (r : Good A S L δ.H okay step)
    (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (w : Sound A S L δ b₀) (v : okay y₀) :
    t₀.visited ⊆ δ.H ∧ ∀ i, Earlier δ x i → Arms.Dag.Top t₀.visited i := by
  induction p with
  | done => exact ⟨empty_subset _,fun _ _ _ m => (notMem_empty _ m).elim⟩
  | @win b c s t x u i p R tr z l ih =>
    obtain ⟨m,n,_⟩ := scan_some z
    obtain ⟨a,f⟩ := ih w v
    refine ⟨insert_subset m (union_subset a (empty_subset _)),?_⟩
    intro j y k q
    have e := y i m n
    rcases mem_insert.mp q with rfl|t
    · exact e
    have h := (mem_union.mp t).resolve_right (notMem_empty _)
    exact (f _ (w.before m) _ h).trans e
  | @loss b c d s t x u v i p R U tr st z l q ih jh =>
    obtain ⟨m,n,_⟩ := scan_some z
    have g := l.valid r w v
    have y := (returned w m l.persists g).1
    obtain ⟨a,f⟩ := ih w v
    obtain ⟨a',f'⟩ := jh y g.state
    refine ⟨insert_subset m (union_subset a a'),?_⟩
    intro j e k t
    have u := e i m n
    rcases mem_insert.mp t with rfl|h
    · exact u
    rcases mem_union.mp h with h|h
    · exact (f _ (w.before m) _ h).trans u
    exact f' _ e _ h

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
