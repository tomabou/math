import NR53.InitLabPeriodAssigned
import NR53.PageSaved

/-! The local evidence stored at an internal card includes its active child names, raw pointer equations and two-terminal search witness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}

section

structure OpenCard (B : Plate F n) (a : Partition n) (γ : Fin n → Bool)
    (s p : Fin n → ℤ) (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n))
    (t : ℕ) (P : FamilyOut F (Fin n)) : Prop where
  split : a.Splits B L
  slim : a.Slender γ
  odd : ∀ i, s i % 2 = 1
  held : j ∈ L
  other : ∃ i ∈ L, i ≠ j
  positive : 0 < t
  len : ∀ i ∈ L, (u i).1 = t
  price : ∀ i ∈ L, p i = stretch B.price j t i
  points : B.Points u L
  inside : B.Inside s j L P
  low : Subtrees B s L B.old B.parts
  real : Realizes (stretch B.price j t) s P (stars F j L)

namespace OpenCard
variable (c : OpenCard B a γ s p u j L t P)
include c

theorem certified
    (e : ∀ k ∈ centers B.pin L, Certified t₁.keys B.price s B.old k (B.cell k) (Q k)) :
    Certified t₁.keys p s u j L (a.session B j L Q) :=
  certify c.split c.odd c.positive c.held c.other c.price c.inside c.low c.real c.len c.points e

theorem query (q : Recover.Query p s j L w v z₀) :
    ∃ w', Recover.Query B.price s j {i | (a.hubs B L).ofAxis i ∈ a.active L} w' v z₀ := by
  rw [c.split.subset]
  apply Packing.query_of_add q
  refine ⟨-(t:ℤ),fun i m e => ?_⟩
  rw [c.price _ m,stretch,ite_eq_right e.symm,sub_eq_add_neg]

theorem search (q : Recover.Query p s j L w v z₀) :
    ∃ T, Wedge.confined (a.hubs B L) (a.active L) T ∧
      ((a.hubs B L).inputRow (Partition.ray B j L)).success z₀ T :=
  c.split.search c.odd c.inside c.low t c.positive c.real q

end OpenCard

end

/-! A tagged upper tree built from the physical shelf. Every new coordinate is a real pair label or the partner of a virtual leaf. -/
inductive TaggedTree (t₁ : Palette n m) (γ : Fin n → Bool) (s : Fin n → ℤ) :
    (Fin n → ℤ) → (Fin n → Pile F) → Fin n → Set (Fin n) →
      Tagged F (Fin n) (Fin (m+n)) → Prop
  | flat {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      (empty : ∀ i ∈ L, (u i).2.1 = 0)
      (q : Certified t₁.keys p s u j L (t₁.terminal F p s j L)) :
      TaggedTree t₁ γ s p u j L (t₁.terminal F p s j L)
  | high {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      {B : Plate F n} {a : Partition n} {t : ℕ} {P : FamilyOut F (Fin n)}
      {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
      (d : OpenCard B a γ s p u j L t P)
      (lower : ∀ k ∈ centers B.pin L, TaggedTree t₁ γ s B.price B.old k (B.cell k) (Q k)) :
      TaggedTree t₁ γ s p u j L (a.session B j L Q)

theorem TaggedTree.certified (c : TaggedTree t₁ γ s p u j L A) :
    Certified t₁.keys p s u j L A := by
  induction c with
  | flat _ v => exact v
  | high d _ ih => exact d.certified ih

theorem tag_shelf (f : Shelf s p u j L P) (o : ∀ i, s i % 2 = 1)
    (e : a.area j = L) (g : a.Slender γ) (b : ThinPile γ u L)
    (v : Past u π p j L) (y : Assigned t₁ π u j L) :
    ∃ A, TaggedTree t₁ γ s p u j L A := by
  induction f generalizing a with
  | flat m z h _ =>
    exact ⟨_,.flat (fun i w => (v i w).1.head.mp (h i w)) (y.base v m z h)⟩
  | @high p u j L P B t m z r l w points info low _ real ih =>
    let a' := a.divide e info low
    have sl : a'.Slender γ := g.divide b points e info low
    have e' : a'.Splits B L := Partition.split e info low
    have child (k) (a₀ : k ∈ centers B.pin L) :
        ∃ A, TaggedTree t₁ γ s B.price B.old k (B.cell k) A :=
      ih k a₀ (e'.cell _ a₀) sl (Partition.below b points info k a₀)
        (v.previous points info l w a₀) (y.previous points info a₀)
    let Q (k) := if a₀ : k ∈ centers B.pin L then (child _ a₀).choose
      else t₁.terminal F p s j L
    refine ⟨_,TaggedTree.high (Q:=Q) (P:=P) (B:=B) (a:=a') (t:=t)
      ⟨e',sl,o,m,z,r,l,w,points,info,low,real _ r⟩ ?_⟩
    intro k a₀
    rw [show Q k = _ from dite_eq_left a₀]
    exact (child _ a₀).choose_spec

/-! A child of a two-axis component has exactly the parent support, even across repeated changes of pivot. -/
def TwoAxes (L : Set (Fin n)) :=
  ∃ i j, ∀ k ∈ L, k = i ∨ k = j

theorem TwoAxes.cases (g : TwoAxes L) (h : j ∈ L) (e : i ∈ L) (d : i ≠ j)
    {k : Fin n} (a : k ∈ L) : k = i ∨ k = j := by
  obtain ⟨u,v,z⟩ := g
  have := z j h
  have := z i e
  have := z k a
  grind

theorem TwoAxes.below {L' : Set (Fin n)} (g : TwoAxes L) (h : L' ⊆ L)
    (a : j ∈ L') (b : ∃ i ∈ L', i ≠ j) : L' = L := by
  obtain ⟨i,d,t⟩ := b
  refine Set.Subset.antisymm h (fun k r => ?_)
  rcases g.cases (h a) (h d) t r with rfl|rfl
  · exact d
  exact a

theorem TwoAxes.only (g : TwoAxes L) (h : j ∈ L) (e : i ∈ L) (d : i ≠ j) :
    ∀ k ∈ L, k ≠ j → k = i := fun _ a n => (g.cases h e d a).resolve_right n

theorem OpenCard.binary (c : OpenCard B a γ s p u j L t P)
    (g : TwoAxes L) (v : b ∈ centers B.pin L) :
    B.cell b = L :=
  g.below (c.inside.subset _ v) (c.low _ v).held (c.low _ v).other

theorem bottom_before (g : B.Points u L) (v : i ∈ L) (m : i ∈ B.cell b) :
    savedName (u i) j.val 0 = savedName (B.old i) b.val 0 := by
  have a := g.exists_at i v
  rw [savedName,ite_eq_right a.ne]
  have t := g.from_old _ v
  rw [savedName,t.height,Pile.pop]
  by_cases c : 0 = (u i).2.1 - 1
  · rw [ite_eq_left c]
    have l := (g.head i v).trans (congrArg Fin.val m)
    simpa only [Pile.top,Pile.datum,← c] using l
  rw [ite_eq_right c,t.cells _ (show 0 < (B.old i).2.1 from by
    rw [t.height];exact Nat.pos_of_ne_zero (Ne.symm c))]
  rfl

end NR53.Branched.Rescan.Period
