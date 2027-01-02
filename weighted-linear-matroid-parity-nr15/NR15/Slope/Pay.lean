import NR15.Slope.Release

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}
  {Y U : Set (Fin n)} {j₁ : ℕ}
variable {y y₀ y₁ : Panel F}

abbrev Move (F : Type) := Panel F × ℕ × ℕ
def wide (x : Move F) := x.1.1.dims.1
def head (x : Move F) := page x.1.1 x.2.1
def arm (x : Move F) := names x.1.1 x.2.1
def go (x : Move F) := stage x.1 x.2.1 x.2.2
def cost (x : Move F) := wide x + 1 + x.2.2 + x.2.2*(arm x).1

theorem paid_head (v : ι → Move F) (b : Budget T) (e : ∀ i, (wide (v i):ℝ) ≤ T i) :
    Paid F v (fun i => head (v i)) T := by
  have x := Fixed.var (F:=F) (X:=Move F × ℕ)
  have a : Fixed F (fun z : Move F × ℕ => fund z.1.1.1 z.1.2.1) := by
    unfold fund Pencil.stack Pencil.pin Pencil.segment
    circuit
  have c : Fixed F (fun z : Move F × ℕ => side z.1.1.1 z.1.2.1) := by
    unfold side Pencil.pin Pencil.segment Pencil.dims
    circuit
  have h : Fixed F (fun x : Move F => (time x.1.1 x.2.1,x.1.1.segment)) := by
    unfold time Pencil.pin Pencil.segment Pencil.stack
    circuit
  exact ((show Fixed F (wide (F:=F)) by unfold wide Pencil.dims; circuit).payTab
    (.bit false) (Pencil.fixed_flag a c x.snd) v b e).pair (h.paid v b)

theorem paid_open (v : ι → Move F) (b : Budget T) (e : ∀ i, (wide (v i):ℝ) ≤ T i) :
    Paid F v (fun i => openAt (v i).1.1 (v i).2.1) T := by
  have h : Fixed F (fun z : Move F => ((fund z.1.1 z.2.1,side z.1.1 z.2.1),0)) := by
    unfold fund side Pencil.stack Pencil.pin Pencil.segment Pencil.dims
    circuit
  exact (h.paid v b).seq ((Pencil.paid_take _).grow 2 (fun i => by
    change Pencil.turnCost (wide (v i)) 0 ≤ _
    simp only [Pencil.turnCost,Nat.cast_zero,Nat.cast_ofNat]
    linarith only [e i,b i]))

theorem paid_slots (v : ι → Move F) (b : Budget T) (e : ∀ i, (wide (v i):ℝ) ≤ T i) :
    Paid F v (fun i => slots (v i).1.1 (v i).2.1 (v i).1.2.1) T := by
  have h : Fixed F (fun s : ((Move F × Bank.Page) × ℕ) =>
      if s.1.2.1 s.2 then s.1.1.1.2.1 s.2 + 1 else s.1.1.1.2.1 s.2) := by circuit
  have f : Fixed F (fun s : Move F × Bank.Page => wide s.1) := by
    unfold wide Pencil.dims; circuit
  exact (Paid.input.pair (paid_head v b e)).seq (f.payTab (.num 0) h _ b e)


end NR15.Slope
