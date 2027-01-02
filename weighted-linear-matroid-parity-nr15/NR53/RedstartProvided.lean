import NR53.InitLabPeriodMultiple
import NR53.KiteCall
import NR53.PackSeal

/-! The root grants a child the actual number of its rows. The total is bounded by the number of physical rows, even when hub identifiers have no supplied enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}
variable {M : ℕ} {b : Packing.Board}
open Packing

def grant (γ : Fin n → Bool) (R : Hubs D₀ G) (k : G) :=
  (Bands.rows γ {i | R.ofAxis i = k}).card

theorem grant_sum (γ : Fin n → Bool) (R : Hubs D₀ G) (S : Set G) :
    ∃ K : Finset G, S ⊆ ↑K ∧ ∑ k ∈ K, grant γ R k ≤ (Bands.rows γ Set.univ).card := by
  let K := univ.image R.ofAxis
  let f (k : G) := Bands.rows γ {i | R.ofAxis i = k}
  have d : (↑K : Set G).PairwiseDisjoint f := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro k a b
    exact h (Eq.trans (Eq.symm (show R.ofAxis k = i from (in_rows.mp a).1))
      (show R.ofAxis k = j from (in_rows.mp b).1))
  refine ⟨K,fun i _ => mem_image.mpr ⟨R.hub i,mem_univ _,R.own i⟩,?_⟩
  change ∑ k ∈ K, (f k).card ≤ _
  rw [← card_biUnion d]
  apply card_le_card
  intro j h
  obtain ⟨i,_,e⟩ := mem_biUnion.mp h
  exact in_rows.mpr ⟨Set.mem_univ _,(in_rows.mp e).2⟩

/-! The positive-address directory still answers each probe after insertion and updating of the root record. -/
namespace Stock

def register (c : Stock F) (x : Cabinet F) (D m n : ℕ) :=
  reg (m+n) c.bound x.1.1 (c.directory x D).1 (c.directory x D).2

theorem Multiple.supplied (r : Multiple δ p₀ H N D c x t₁ γ R S Q₀)
    (e : 0 < δ) (z : c.Present x R γ D m N)
    (v : 0 < M) (h : M ≤ N) (d : D+1 ≤ c.bound) (w : M ≤ c.bound)
    (f : (Bands.rows γ Set.univ).card ≤ M)
    (a : (Packing.marked (base (recount n (litData x.1.1)))).card ≤ M) :
    Supplied δ p₀ (smallFee δ H N) M N D (base (recount n (litData x.1.1)))
      (c.register x D m n) R S (axisPrice n x) (Front.paint n x.1.1) Q₀ (grant γ R) := by
  obtain ⟨K,l,b⟩ := grant_sum γ R S
  refine ⟨v,h,z.tags_fit,?_,d,⟨K,l,b.trans f⟩,w,a,smallFee_nn e _ _,?_⟩
  · exact (z.runtime.range).2.1
  intro k g
  refine ⟨(r.data k g).certified.shelf.real r.odd,fun t => ?_⟩
  apply r.answer k g
  intro i h
  exact (store_other _ _ (Nat.ne_of_gt (show 0 < i from h))).symm

end Stock

end NR53.Branched.Rescan.Period
