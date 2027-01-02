import NR15.Frost.Access

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

open NR15.Loom
variable {s : RowBook F} {T : ι → ℝ} {K₀ : ι → Mem Bool}

def replaced (s : RowBook F) :=
  rectangle (rank s) (size s) (retrieve s)

def putMatrix (y : Cabinet F) (A : Grid F) : Cabinet F :=
  let z := y.1.1.1.1
  (((((z.1,z.2.1,A,z.2.2.2),y.1.1.1.2),y.1.1.2),y.1.2),y.2)

def copy (s : RowBook F) := putMatrix (restoreAll s.1) (replaced s)
theorem pay_copy (s : ι → RowBook F)
    (z : ∀ i, Costs (restoreAll (s i).1).1 (K₀ i) (T i))
    (d : ∀ i, rare (page (Loom.profile (s i).1) (K₀ i)) (retrieve (s i))) :
    Paid F (fun i => (s i,K₀ i)) (fun i => copy (s i)) T := by
  let m := fun i => (s i).1
  have a : Budget T := fun i => (z i).bound.one
  have u := Fixed.var (F := F) (X := Mid F)
  have v := Fixed.var (F := F) (X := Mid F × ℕ)
  have q := Fixed.var (F := F) (X := (Mid F × ℕ) × ℕ)
  have k := u.fst.fst.fst.fst.fst
  have f := v.fst.fst.fst.fst.fst
  have g := q.fst.fst.fst.fst.fst.fst
  have l (i) := (z i).bound.total
  have e := k.fst.payTab (.num 0) (fromPin_cost f v.fst.snd v.snd) m a l
  have h := k.fst.payTab (.lit 0) (undoRow_cost f v.fst.snd f.snd.snd.snd v.snd) m a l
  have r := k.fst.payTab blank_cost (pop_cost v.fst.snd v.snd) m a l
  have c := pay_matrix s (fun i => ⟨⟨(z i).bound.width,(z i).bound.labels,(z i).bound.keep⟩,(z i).bound.due⟩) d
  have t := u.fst.snd.fst.payRect k.fst (undoRow_cost g q.fst.fst.snd
    (q.fst.fst.fst.snd.snd.get q.fst.snd) q.snd) m a
      (fun i => ⟨(z i).depth,l i,(z i).work⟩)
  have y := Paid.input (F:=F) (T:=T) (a:=fun i => (s i,K₀ i))
  have p := (u.fst.paid m a)
  have s := (y.fst.fst.seq (k.paid m a)).pair ((y.fst.fst.seq e).pair (c.pair (y.fst.fst.seq h)))
  have d := y.fst.fst.seq p
  exact (((s.pair d.fst.fst.snd).pair d.fst.snd).pair (d.snd.fst.pair (y.fst.fst.seq t))).pair (y.fst.fst.seq r)



end NR15.Frost
