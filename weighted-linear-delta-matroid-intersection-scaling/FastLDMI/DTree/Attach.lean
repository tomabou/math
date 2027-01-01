import FastLDMI.DTree.Detect

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

/-! # Attaching two terminal rows to the line solver -/

def names (i j : T) : Bool → T := fun b => if b then j else i

def edge (x : Ends T) (B : Matrix (Axes T I) (Axes T I) K) : Matrix Bool Bool K :=
  match x with
  | none => bar 1
  | some (i,j) => -(B.submatrix (inl ∘ names i j) (inl ∘ names i j))

def rows (x : Ends T) (B : Matrix (Axes T I) (Axes T I) K) : Matrix Bool (Axes T I) K :=
  match x with
  | none => 0
  | some (i,j) => -(B.submatrix (inl ∘ names i j) id)

omit [Fintype T] [DecidableEq T] in
theorem inj {i j : T} (n : i ≠ j) : Function.Injective (names i j) := by
  rintro (_|_) (_|_) h <;> simp [names,n,n.symm] at *

omit [Fintype T] in
theorem names_set (i j : T) : univ.image (names i j) = {i,j} := by
  ext v
  simp [names,or_comm,eq_comm]

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
theorem edge_alt {B : Matrix (Axes T I) (Axes T I) K} (a : Alt B) (x : Ends T) :
    Alt (edge x B) := by
  rcases x with _|⟨i,j⟩
  · exact bar_alt _
  refine ⟨fun k => ?_,fun k l => ?_⟩
  · exact (congrArg Neg.neg (a.diag (inl (names i j k)))).trans neg_zero
  exact congrArg Neg.neg (a.skew (inl (names i j k)) (inl (names i j l)))

omit [DecidableEq V] in
theorem negate {A : LDMI.Mat V K} {d : Finset V} (u : Reg A d) :
    Reg (fun i j => -A i j) d := by
  intro v h
  refine u v ⟨h.1,fun i m => ?_⟩
  simpa [mv,neg_mul] using h.2 i m

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
theorem copies_eq (m : Axes T I → Axes T I)
    {B : Matrix (Axes T I) (Axes T I) K} (a : Alt B) (i j : T) :
    copies m (edge (some (i,j)) B) (rows (some (i,j)) B) B =
    (fun l r => -Match.restricted (Port.copy inl m B) (names i j) id l r) := by
  funext l r
  rcases l with l|(l|l) <;> rcases r with r|(r|r) <;> try rfl
  · exact (neg_neg _).trans (a.skew (inl (names i j r)) (m l))
  · exact (neg_neg _).trans (a.skew (inl (names i j r)) l)

variable {x : Ends T} {G : Type} [Fintype G] [DecidableEq G] {g : Axes T I → G}

theorem offered (s : Seat A c U p w P u₀.toBed M) (ok : admissible s x)
    {a : Heads g} (e : Port.hub a = u₀.m) :
    let B := tight u₀.q u₀.B
    ∃ l, IsUnit (table a (atoms K l) (edge x B) (rows x B) B).det := by
  intro B
  rcases x with _|⟨i,j⟩
  · exact ⟨a,empty_case a one_ne_zero _ _⟩
  obtain ⟨n,_,d,r⟩ := ok
  have y := (Match.tag_test (inj n) Function.injective_id s.layout.table univ d).mp
    (by rwa [names_set,image_id])
  have v : Complete (copies (Port.hub a) (edge (some (i,j)) B) (rows (some (i,j)) B) B) d := by
    rw [e,copies_eq _ (tight_alt (show Alt u₀.B from s.sheet.alt (Span.all _)) u₀.q)]
    exact negate y
  obtain ⟨l,_,p,_⟩ := found_header v
  exact ⟨l,p⟩

theorem holds (a : Heads g) (B : Matrix (Axes T I) (Axes T I) K) (n : x = none) :
    IsUnit (table a (atoms K a) (edge x B) (rows x B) B).det := by
  subst x
  exact empty_case a one_ne_zero _ _

end Root

end
end FastLDMI.DTree
