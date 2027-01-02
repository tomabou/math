import NR15.Frost.Motion
import NR15.Run.Compile
import NR53.SumTab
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

abbrev Cache (F : Type) := Mem ℕ × Grid F
abbrev RowBook (F : Type) := Mid F × Cache F
def size (x : RowBook F) := x.1.1.1.1.1.1.1
def rank (x : RowBook F) := x.1.1.1.1.1.1.2
def pos (x : RowBook F) (i : ℕ) := x.1.1.1.1.1.2.1 i
def scalar (x : RowBook F) (i : ℕ) := (Pile.top (x.1.2 i).2).2.2.1

def unroll (x : RowBook F) (i j : ℕ) :=
  let k := pos x i
  let v := x.2.2
  v i j + scalar x j * v i k + scalar x i * (v k j + scalar x j * v k k)
def opening (x : RowBook F) (i : ℕ) :=
  decide (i < rank x) && (x.1.2 i).1
def frozen (x : RowBook F) (i : ℕ) :=
  (x.1.2 i).1 && decide (x.2.1 i = (x.1.2 i).2.2.1)
def select (x : RowBook F) (i : ℕ) :=
  opening x i && frozen x i
def line (x : RowBook F) (i : ℕ) :=
  if select x i then tab (0:F) (size x) (unroll x i) else x.2.2 i
def newer (x : RowBook F) := tab (fun _ => 0) (size x) (line x)
def cut (x : RowBook F) (i : ℕ) :=
  if (x.1.2 i).1 then min (x.2.1 i) ((x.1.2 i).2.2.1-1) else x.2.1 i
def renew (x : RowBook F) : Cache F := (tab 0 (size x) (cut x), newer x)
def priceAt (x : RowBook F) (i : ℕ) := if opening x i then size x else 0
def cost (x : RowBook F) := (∑ i : Fin (size x), priceAt x i.val) + size x + 1

theorem fixed_select : Fixed F (fun x : RowBook F × ℕ => select x.1 x.2) := by
  unfold select opening frozen rank
  circuit
theorem fixed_cut : Fixed F (fun x : RowBook F × ℕ => cut x.1 x.2) := by
  unfold cut
  have a := Fixed.var (F:=F) (X:=RowBook F × ℕ)
  have m := a.fst.fst.snd.get a.snd
  have v := a.fst.snd.fst.get a.snd
  exact m.fst.branch (Run.smaller v (m.snd.snd.fst.dec (.num 1))) v
theorem fixed_unroll :
    Fixed F (fun x : (RowBook F × ℕ) × ℕ => unroll x.1.1 x.1.2 x.2) := by
  unfold unroll scalar pos Pile.top Pile.datum
  circuit


end NR15.Frost
