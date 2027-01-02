import NR15.Root.HiFiber

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Twig
open NR53.Phys NR53.Front NR53.Wedge NR53.Skew Matrix NR15.Mast
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR53.Packing
variable {F : Type} [Field F] [DecidableEq F] {n b g t : ℕ}
  {A B C D K : Matrix (Fin n) (Fin n) F} {j i k : Fin n} {L G : Set (Fin n)}
  {r s a : Fin n → Fin n} {h h' : Fin n → Pile F}
  {u v u' v' : Fin n → Fin n → F} {d e : Plate F n}
  {p q z w : Fin n → ℤ} {P Q : FamilyOut F (Fin n)}
  {x y : Cabinet F}
open NR53.Phys.Bands.Level (Sound Own)

open NR53.Phys.Bands.Level (past depth)
open NR15.Flag.Ordered

theorem Rich.parents (w₀ : Rich x r A b j L) (a : b < depth x j.val) :
    ∃ d : Plate F n, ∃ p P u v,
      d.Points (past x b) L ∧ d.Inside p j L P ∧ Children A r j L d u v ∧
      (∀ k ∈ centers d.pin L, Shelf p d.price d.old k (d.cell k) (d.parts k)) ∧
      ∀ i ∈ L, TrueDepth (d.old i) := by
  obtain ⟨h,p,q,P,u,y,w,l,g⟩ := w₀.tree
  have α := w.move (r:=p) (fun _ _ => rfl) y.pile
  have β := g.change (h':=past x b) (fun i m => Or.inr (y.pile i m)) (fun _ _ => rfl)
  have γ (i : Fin n) (m : i ∈ L) := (l _ m).same (y.pile _ m)
  cases α with
  | flat m _ h =>
    have q := (γ _ m).head.mp (h _ m)
    rw [Bands.Level.past_depth] at q
    omega
  | @high _ _ _ _ _ d _ _ _ _ _ _ b₀ q₀ y₀ =>
    obtain ⟨v,g₁⟩ := β.opened b₀ q₀
    refine ⟨d,q,P,u,v,b₀,q₀,g₁,y₀,?_⟩
    intro i m
    exact lower_depth b₀ γ q₀ (q₀.child i m) i rfl

theorem inside (x : Cabinet F) (i k : Fin n) (b : ℕ) :
    Slice.inside x b i.val k.val = edge (Pile.top (past x b i)).2.2.2 i.val k.val := by
  rw [Slice.inside,Slice.pileAt,Pile.slice_agrees]; rfl

theorem Rich.compare (m₀ : Rich x r A b j L) (m₁ : Rich y s B g j L)
    (u₀ : b < depth x j.val) (u₁ : g < depth y j.val)
    (c : ∀ i ∈ L, Clone (past x b i) (past y g i))
    (e₀ : ∀ i ∈ L, ∀ k ∈ L, A i k = B i k) (i₀ : i ∈ L) (k₀ : k ∈ L) :
    Slice.inside x b i.val k.val = Slice.inside y g i.val k.val := by
  obtain ⟨d,_,_,_,_,p,q,r',a,t⟩ := m₀.parents u₀
  obtain ⟨e,_,_,_,_,p',q',r₁,_⟩ := m₁.parents u₁
  rw [inside,inside,p.entry i i₀ k k₀,p'.entry i i₀ k k₀]
  exact same_entry r' q a t r₁ q' (parallel p p' c) e₀ i₀ k₀

end Twig
end NR15.Root.High
