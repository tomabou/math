import NR15.Flag.TorchFee
/-! Tabulating a family whose member costs may vary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {X Y : Type} {a : ι → X} {n : X → ℕ} {h : X → Y}
    {g : X × ℕ → Y} {d : X × ℕ → ℕ}

def table (n : X → ℕ) (h : X → Y) (g : X × ℕ → Y) (x : X) :=
  tab (h x) (n x) (fun i => g (x,i))
def write (g : X × ℕ → Y) (z : (X × ℕ) × Mem Y) :=
  store z.2 z.1.2 (g z.1)

theorem table_scan (x : X) (m : ℕ) :
    inner (write g) (fun x _ => h x) x m =
      tab (h x) m (fun i => g (x,i)) := by
  induction m with
  | zero => funext i;exact (tab_out _ _ (Nat.zero_le _)).symm
  | succ m ih =>
    rw [← tab_succ,← ih];rfl

theorem quick_write (v : Quick F d g) :
    Quick F (fun z : (X × ℕ) × Mem Y => d z.1) (write g) := by
  have b := Quick.unit (fun z : (X × ℕ) × Mem Y => d z.1)
  have p := (Fixed.var (F:=F)).paid id b
  have k := p.fst.seq (v.app b (fun _ => le_add_of_nonneg_right zero_le_one))
  exact (p.snd.pair (p.fst.snd.pair k)).thenFixed
    (show Fixed F (fun z : Mem Y × ℕ × Y => store z.1 z.2.1 z.2.2) by circuit) b

theorem paid_table (u : Fixed F n) (m : Fixed F h) (v : Quick F d g)
    (b : Budget T) (e : ∀ i, ((∑ j ∈ range (n (a i)), (d (a i,j)+1):ℕ):ℝ) ≤ T i) :
    Paid F a (table n h g ∘ a) T :=
  (priced_inner (d:=d) u m.empty (quick_write v) b e).congr (fun _ => table_scan _ _)

end NR15.Flag.Aux.Torch
