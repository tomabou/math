import NR15.Frost.Recall
import NR15.Frost.Climb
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

theorem fixed_recover :
    Fixed F (fun t : (RowBook F × ℕ) × ℕ => recover t.1.1 t.1.2 t.2) := by
  have a := Fixed.var (F:=F) (X:=(RowBook F × ℕ) × ℕ)
  have t := a.fst.fst.fst
  have b := t.fst.fst.fst.fst
  have i := a.fst.snd
  have j := a.snd
  have e : Fixed F (fun t : (RowBook F × ℕ) × ℕ => frozen t.1.1 t.1.2) := by
    unfold frozen
    circuit
  exact e.branch (Fixed.by_test ((b.snd.fst.get i).eq (b.snd.fst.get j))
    (Fixed.by_test ((top_cost (t.snd.get i).snd).snd.fst.eq (top_cost (t.snd.get j).snd).snd.fst)
      (.lit 0) ((a.fst.fst.snd.snd.get i).get j))
    (.lit 0)) (fromInside_cost b t.snd i j)

theorem fixed_retrieve :
    Fixed F (fun t : ((RowBook F × Mem ℕ) × ℕ) × ℕ => retrieve t.1.1.1 t.1.2 t.2) := by
  have a := Fixed.var (F:=F) (X:=((RowBook F × Mem ℕ) × ℕ) × ℕ)
  have t := a.fst.fst.fst.fst
  have b := t.fst.fst.fst.fst
  have k := undoAt_cost b t.snd a.fst.snd a.snd
  exact (k.sub (fromInside_cost b t.snd a.fst.snd a.snd)).add
    (((a.fst.fst.fst.pair a.fst.snd).pair a.snd).seq fixed_recover)

theorem pay_matrix (s : ι → RowBook F)
    (z : ∀ i, Islet.Allowed (Loom.profile (s i).1) (K₀ i) (T i))
    (q : ∀ i, rare (page (Loom.profile (s i).1) (K₀ i)) (retrieve (s i))) :
    Paid F (fun i => (s i,K₀ i)) (fun i => rectangle (rank (s i)) (size (s i)) (retrieve (s i))) T := by
  have b : Budget T := fun i => (z i).one
  have u := Fixed.var (F := F) (X := Mid F)
  have v := Fixed.var (F := F) (X := Mid F × ℕ)
  have g := v.fst.fst.fst.fst.fst
  have e : Paid F (fun i => (s i).1) (fun i => faces (s i).1) T :=
    u.fst.fst.fst.fst.fst.fst.payTab (.num 0) (fromPin_cost g v.fst.snd v.snd)
      _ b (fun i => (z i).total)
  have a := Paid.input (F:=F) (a:=fun i => (s i,K₀ i)) (T:=T)
  have m := Fixed.var (X:=RowBook F × Mem ℕ) (F:=F)
  exact ((a.fst.pair (a.fst.fst.seq e)).pair a.snd).seq
    (Tide.grid ((m.fst.fst.pair m.snd).seq fix_profile) fixed_retrieve z q)


end NR15.Frost
