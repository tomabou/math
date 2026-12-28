import GMP.Panels.Packet

/-!
# Level lists and rectangles of a fixed physical table

A name at a noncentral level denotes the slot of smaller level. The same
index addresses its mate in the next rectangle. At the center both slots
are present. Reading the mate there only reverses each central pair.
All methods that form the numerical arrays use the supplied finite lists.
-/

namespace GMP.Panels

open Matrix Finset UMP.Shell.Chain

/-- The alternating table before any elimination. All records, including
zero copies, use the same two-slot convention. Sources are fixed points. -/
structure PhysicalBoard (X : Type) (k : ℕ) where
  level : X → ℕ
  mate : X → X
  active : X → Bool
  contact : Matrix X X Bit
  invol : Function.Involutive mate
  source : ∀ x, level x = 0 → mate x = x
  gain : ∀ x, level x ≠ 0 → level x + level (mate x) = 2*k+2
  skew : ∀ x y, contact x y = -contact y x
  tight : Complementary (2*k+1) level contact

/-- One name for each position available at each level. Widths may vanish. -/
def Code (X : Type) (n : ℕ) : List ℕ → Type
  | [] => Fin n → X
  | r::ds => (Fin n → X) × Code X r ds

namespace Code

variable {X : Type} {n r k : ℕ} {ds : List ℕ}

def name (n : ℕ) : (ds : List ℕ) → Code X n ds → Fin n → X
  | [] => fun c => c
  | _::_ => fun c => c.1

def Row (L : X → ℕ) (d : ℕ) (u : Fin n → X) : Prop :=
  (∀ i, L (u i) = d) ∧ (∀ x, L x = d → ∃ i, u i = x)

def Exact (L : X → ℕ) (n : ℕ) : (ds : List ℕ) → Code X n ds → Prop
  | [] => fun c => Row L 0 c
  | r::ds => fun c => Row L (ds.length+1) c.1 ∧ Exact L r ds c.2

theorem Exact.top {L : X → ℕ} {c : Code X n ds} (ok : Exact L n ds c) :
    Row L ds.length (name n ds c) := by
  cases ds with
  | nil => exact ok
  | cons => exact ok.1

variable (B : PhysicalBoard X k)

/-- The mathematical rectangles used by the actual ordered program. -/
def form (n : ℕ) : (ds : List ℕ) → Code X n ds → Program.Matrices n ds
  | [] => fun c => fun i => B.active (c i)
  | r::ds => fun c =>
    (fun j i => B.contact (name r ds c.2 i) (B.mate (c.1 j)),form r ds c.2)

/-- Pairs which can be queried at the top. One may omit the opposite
orientations without affecting existence of a successful query. -/
def central (c : Code X n ds) (i j : Fin n) : Prop :=
  B.mate (name n ds c i) = name n ds c j

def queries [DecidableEq X] (c : Code X n ds) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)).filter
    fun p => decide (B.mate (name n ds c p.1) = name n ds c p.2)

theorem mem_queries [DecidableEq X] (c : Code X n ds) (i j : Fin n) :
    (i,j) ∈ queries B c ↔ central B c i j := by
  simp [queries,central]

section Census

variable [Fintype X]

def width (L : X → ℕ) (d : ℕ) : ℕ := Fintype.card {x : X // L x = d}

def widths (L : X → ℕ) : ℕ → List ℕ
  | 0 => []
  | d+1 => width L d :: widths L d

theorem widths_length (L : X → ℕ) (d : ℕ) : (widths L d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [widths,List.length_cons,ih]

noncomputable def listAt (L : X → ℕ) (d : ℕ) : Fin (width L d) → X :=
  fun i => ((Fintype.equivFin {x : X // L x = d}).symm i).val

theorem listAt_row (L : X → ℕ) (d : ℕ) : Row L d (listAt L d) := by
  refine ⟨fun i => ((Fintype.equivFin {x : X // L x = d}).symm i).property,fun x hx => ?_⟩
  let e := Fintype.equivFin {x : X // L x = d}
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

noncomputable def enumerate (L : X → ℕ) : (d : ℕ) → Code X (width L d) (widths L d)
  | 0 => listAt L 0
  | d+1 => (listAt L (d+1),enumerate L d)

theorem enumerate_exact (L : X → ℕ) (d : ℕ) :
    Exact L _ _ (enumerate L d) := by
  induction d with
  | zero => exact listAt_row L 0
  | succ d ih =>
    refine ⟨?_,ih⟩
    change Row L ((widths L d).length + 1) (listAt L (d+1))
    rw [widths_length]
    exact listAt_row L _

theorem widths_sum (L : X → ℕ) (d : ℕ) :
    (widths L d).sum = (univ.filter (fun x => L x < d)).card := by
  classical
  induction d with
  | zero => simp [widths]
  | succ d ih =>
    have join : univ.filter (fun x => L x < d+1) =
        univ.filter (fun x => L x = d) ∪ univ.filter (fun x => L x < d) := by
      ext x
      simp
      omega
    have dis : Disjoint (univ.filter (fun x => L x = d)) (univ.filter (fun x => L x < d)) := by
      rw [disjoint_left]
      intro x hx hy
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    rw [widths,List.sum_cons,ih,join,card_union_of_disjoint dis]
    simp [width,Fintype.card_subtype]

theorem width_bound (L : X → ℕ) (d : ℕ) :
    width L d + (widths L d).sum ≤ Fintype.card X := by
  have e := widths_sum L (d+1)
  rw [widths,List.sum_cons] at e
  exact e.trans_le (card_le_univ _)

end Census
end Code
end GMP.Panels
