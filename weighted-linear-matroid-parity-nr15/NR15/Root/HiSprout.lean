import NR15.Root.HiTwin
import NR15.Mast.Broad
import NR53.UncutSpan
import NR53.RibbonRead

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

structure Rich (x : Cabinet F) (r : Fin n → Fin n) (A : Matrix (Fin n) (Fin n) F)
    (b : ℕ) (j : Fin n) (L : Set (Fin n)) : Prop where
  site : L = Bands.Level.cell x b j
  tree : ∃ h p q P u, At x b h L j ∧ Shelf q p h j L P ∧
    (∀ i ∈ L, TrueDepth (h i)) ∧ Tree A r h j L u

structure Archive (x : Cabinet F) (r : Fin n → Fin n) (A : Matrix (Fin n) (Fin n) F) : Prop where
  sound : Sound n x
  pairs : Binary r
  broad : Bound.Broad n x
  top : ∀ i : Fin n, Rich x r A 0 (currentPin n x i) (Bands.Level.region n x i)

theorem lower_depth (p₀ : d.Points h L) (g₀ : ∀ i ∈ L, TrueDepth (h i))
    (q₀ : d.Inside q j L P) (a₀ : k ∈ centers d.pin L) :
    ∀ i ∈ d.cell k, TrueDepth (d.old i) := by
  intro i m
  have l := q₀.subset k a₀ m
  exact ((g₀ _ l).below.pop (p₀.exists_at _ l)).same (symmetric (p₀.from_old _ l))

namespace Rich
variable (w₀ : Rich x r A b j L)
include w₀

theorem next (q₀ : Sound n x) (m : i ∈ L) (e₁ : i ∈ Bands.Level.cell x (b+1) k) :
    Rich x r A (b+1) k (Bands.Level.cell x (b+1) k) := by
  obtain ⟨h,p,q,P,u,t₀,s₀,w,o⟩ := w₀.tree
  cases s₀ with
  | flat _ _ u₀ =>
    have y₀ := ((w i m).head.mp (u₀ i m)).symm.trans (t₀.pile i m).height
    rw [Bands.Level.past_depth] at y₀
    have := e₁.1
    omega
  | @high _ _ _ _ _ d _ _ _ _ _ _ p₁ a₀ v₀ =>
    obtain ⟨v,u₁⟩ := o.opened p₁ a₀
    have h' : d.pin i = k := Fin.ext ((t₀.step p₁ _ m).symm.trans e₁.2)
    have l : k ∈ centers d.pin L := h' ▸ a₀.child i m
    have c := t₀.next q₀ p₁ a₀ l
    refine ⟨rfl,d.old,d.price,q,d.parts k,v,?_⟩
    rw [← c.site]
    exact ⟨c,v₀ k l,lower_depth p₁ w a₀ l,u₁.trees _ l⟩

theorem positive (p₁ : IndexStack.wide j L) (h₀ : Binary r) (m : i ∈ L) :
    b < Bands.Level.depth x i.val := by
  obtain ⟨h,p,q,P,u,t₀,_,_,o⟩ := w₀.tree
  cases o with
  | leaf _ a₁ =>
    obtain ⟨l,l',a,b,e,f,g⟩ := p₁
    exact False.elim (g (h₀ l j l' ((a₁ l).mp a) ((a₁ l').mp b) e f))
  | node _ _ _ p₁ => exact t₀.bound p₁ _ m

end Rich

namespace Archive
variable (w₀ : Archive x r A)
include w₀

theorem get (m : i ∈ Bands.Level.cell x b j) :
    Rich x r A b j (Bands.Level.cell x b j) := by
  induction b generalizing j with
  | zero =>
    obtain ⟨rfl,u⟩ := Bands.Level.first_cell w₀.sound.own m
    rw [u]
    exact w₀.top i
  | succ b ih =>
    obtain ⟨k,e⟩ := (Bands.Level.layers w₀.sound.own w₀.sound.order b).covers i
      (Nat.le_of_succ_le m.1)
    exact (ih e).next w₀.sound e m

theorem extent (i : Fin n) : Bands.Level.extent x i.val = Bands.Level.depth x i.val := by
  suffices h : ∀ g, g < Bands.Level.extent x i.val ↔ g < Bands.Level.depth x i.val by
    exact le_antisymm (le_of_not_gt (fun u => (lt_irrefl _ ((h _).mp u))))
      (le_of_not_gt (fun u => (lt_irrefl _ ((h _).mpr u))))
  intro g
  rw [Bands.Level.extent_iff w₀.sound,Bands.Level.big_iff w₀.sound]
  constructor
  · rintro ⟨b,y⟩
    rw [Bands.Level.area w₀.sound b] at y
    have z := Bands.Level.location (i:=i) w₀.sound b
    exact (w₀.get z).positive y w₀.pairs z
  intro h
  have l := Bands.Level.location (i:=i) w₀.sound h.le
  have o := ((Bands.Level.layers w₀.sound.own w₀.sound.order g).tree _ ⟨_,l⟩).here
  rw [Bands.Level.area w₀.sound h.le]
  exact ⟨h.le,Bands.wide_of_shape o (w₀.broad _ _ o
    ((Bands.Level.step ((Bands.Level.layers w₀.sound.own w₀.sound.order g).tree _ ⟨_,l⟩) l h).1 _ o))⟩

end Archive
end Twig
end NR15.Root.High
