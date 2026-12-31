import NR53.InitLabPeriodRoots
import NR53.GroupFixed

/-! The disjoint blocks of all non-dummy roots have exactly the displayed costs and sides for the outer recovery call. -/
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
open Phys.Bands.Level Tables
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
namespace Stock

def blocks (t₁ : Palette n m) (R : Hubs D₀ G) (k : G) :=
  t₁.keys.block {i | R.ofAxis i = k}

structure Multiple (δ : ℝ) (p₀ : Recovery.Book.Solver F) (H N D : ℕ)
    (c : Stock F) (x : Cabinet F) (t₁ : Palette n m)
    (γ : Fin n → Bool) (R : Hubs D₀ G) (S : Set G)
    (Q₀ : G → Tagged F (Fin n) (Fin (m+n))) : Prop where
  odd : ∀ i, Front.paint n x.1.1 i % 2 = 1
  data : ∀ k ∈ S, Produced c t₁ γ (Front.paint n x.1.1) H
      (axisPrice n x) (piles n x) (R.hub k) {i | R.ofAxis i = k} (Q₀ k)
  answer : ∀ k ∈ S, ∀ book, Set.EqOn (c.directory x D).2 book {i | 0 < i} →
    Served δ p₀ (smallFee δ H N) N D (Bands.rows γ {i | R.ofAxis i = k}).card
      ((c.bound,m+n),(c.directory x D).1 (R.hub k).val,book) (Q₀ k)
      (R.hub k) {i | R.ofAxis i = k} (axisPrice n x) (Front.paint n x.1.1)

theorem Multiple.charges (r : Multiple δ p₀ H N D c x t₁ γ R S Q₀)
    (e : Wedge.Compatible (axisPrice n x) (Front.paint n x.1.1) Ω (matrixForm D₀.form)) :
    Groups.Prices R S (axisPrice n x) (Front.paint n x.1.1) Ω Q₀ t₁.keys.fee
      (blocks t₁ R) := by
  have y (k) (u : k ∈ S) := (r.data k u).certified
  refine ⟨fun k u => (y k u).held.blank,?_,e,fun k u => (y k u).held.priced,?_⟩
  · intro k u _ _ _ _ v
    exact (((y _ u).shelf.real r.odd).bound v).1
  intro i _ k _ h
  exact Set.disjoint_left.mpr fun _ a b => h ((Eq.symm a).trans b)

/-! All roots share the same archive. After writing the root page at zero every admissible query still has its certified answer. -/
section
variable [Fintype U]

def ReadyOn (c : Stock F) (x : Cabinet F) (t₁ : Palette n m)
    (γ : Fin n → Bool) (R : Hubs D₀ G) (S : Set G) (H D : ℕ) :=
  ∀ k ∈ S, Trail c t₁ γ (Front.paint n x.1.1) (leafPrice n x) H D
    (axisPrice n x) (piles n x) (R.hub k) {i | R.ofAxis i = k}

theorem issue_all (v : c.Present x R γ D m N) (y : Stacked R x pieces)
    (r : c.ReadyOn x t₁ γ R S H D) (e : Service δ p₀ C₀ (Front.paint n x.1.1) γ) :
    ∃ Q, Multiple δ p₀ H N D c x t₁ γ R S Q := by
  have h (k) (u : k ∈ S) := (r k u).issue e (v.issuing y) (v.target y k)
  let Q (k) := if u : k ∈ S then (h k u).choose else fun _ _ _ _ _ => False
  refine ⟨Q,e.odd,?_,?_⟩
  · intro k u
    rw [show Q k = _ from dite_eq_left u]
    exact (h k u).choose_spec.1
  intro k u book f
  rw [show Q k = _ from dite_eq_left u]
  have p := (h k u).choose_spec.2 book ⟨Nat.succ_pos _,f⟩
  have a := WalkData.root_read _ _ ((v.current y).bound (R.hub k))
  simp only [directory]
  rw [show (c.install x).references (R.hub k).val =
    (c.install x).link (R.hub k).val from a]
  rw [WalkData.handle,v.runtime.cap] at p
  exact p

end

end Stock

end NR53.Branched.Rescan.Period
