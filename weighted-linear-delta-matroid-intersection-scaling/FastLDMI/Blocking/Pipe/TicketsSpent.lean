import FastLDMI.Blocking.Pipe.NewNames

/-! No ticket pays for two new earlier columns in a depth-first pass. -/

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

theorem Walk.names {q : Y → ℕ} (r : Good A S L δ.H okay step)
    (d : Meters step okay q) (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R t₀)
    (w : Sound A S L δ b₀) (v : okay y₀)
    (a : Vault δ b₀ F U) (n : δ.origins t₀ ⊆ U) :
    q y₁ + (δ.free b₁ U).card ≤ q y₀ + (δ.free b₀ U).card + fee tag ans := by
  induction p generalizing U with
  | @done b s t x u r R z c =>
    have e := d s v _ _ _ _ _ _ _ c
    have f := anon_fee (tag:=t) (ans:=planOf r)
    have l := card_le_card (a.decreases w (commits (a₁:=δ.anchor) (r:=r)))
    omega
  | win z l ih =>
    rw [includes,insert_subset_iff,union_subset_iff] at n
    have u := ih w v a n.2.1
    simpa only [fee,Option.isSome_some,if_true] using u
  | @loss b c j s t x u v i p R W tr st z l e ih jh =>
    rw [includes,insert_subset_iff,union_subset_iff] at n
    have m := (scan_some z).1
    have g := l.valid r w v
    obtain ⟨h,k,_⟩ := returned w m l.persists g
    have y := l.smaller r w v m n.2.1
    have f := ih w v (a.sub (erase_subset _ _)) y
    have z' := jh h g.state (a.mono (l.persists.chain Persists.link)) n.2.2
    have x := first_charge (b₀:=b) (δ:=δ) (i:=i) n.1
    have w := last_charge g.sound (a.mono l.persists) Persists.link m k
    simp only [fee,Option.isSome_none,Bool.false_eq_true,if_false] at f
    unfold resume at z'
    omega

theorem free_width (_w : Sound A S L δ b₀)
    (l : ∀ i ∈ (L \ S) \ δ.H, δ.ord i ∈ δ.marked)
    (s : U ⊆ L \ S) : δ.free b₀ U ⊆ U ∩ δ.H := by
  intro i m
  obtain ⟨k,e⟩ := spendable.mp m
  exact mem_inter.mpr ⟨k,by_contra (fun h =>
    e _ (l _ (mem_sdiff.mpr ⟨s k,h⟩)) rfl)⟩

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
