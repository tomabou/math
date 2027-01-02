import NR15.Flag.SightRise

/-! The final position of every column can be found once
per block of probes. Codes zero and one denote an old column
and a raw axis respectively. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Sight
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



abbrev PanelLog (F : Type) := Site F × Archive F
def rawPivot (x : Site F) (k : ℕ) := Bottom.pivot (x.1,slot x k)
def lastCard (x : PanelLog F) (k : ℕ) : Card := (x.2.2 k).1.1
def retouch (x : PanelLog F) (k : ℕ) (q : Mem ℕ) :=
  let c := lastCard x k
  store (scatter (Bundle.count c.1) c.2 (fun j => Bundle.name c.1 j + 2) q)
    (rawPivot x.1 k) 1
def record (x : PanelLog F) := scan (fun _ => 0) (retouch x)
def modes (x : PanelLog F) := record x (size x.1)

theorem update (x : PanelLog F) (k : ℕ) :
    record x (k+1) = retouch x k (record x k) := rfl

variable {a₀ : ι → PanelLog F} {U : ι → ℝ}

theorem paid_modes (b : Budget T) (u : Budget U)
    (w : ∀ i, (size (a₀ i).1:ℝ)*U i ≤ T i)
    (h : ∀ i j, j < size (a₀ i).1 → (Bundle.count (lastCard (a₀ i) j).1:ℝ) ≤ U i) :
    Paid F a₀ (modes ∘ a₀) T := by
  let k := fun i => size (a₀ i).1
  let s := fun i => record (a₀ i)
  have p : Fixed F (fun t : PanelLog F => size t.1) := by circuit
  have t : Fixed F (fun _ : PanelLog F => (fun _ : ℕ => (0:ℕ))) := by circuit
  refine Paid.loop (n:=k) (s:=s) b u 1 (by simpa using w)
    (p.paid a₀ b) (t.paid a₀ b) ?_
  let v := fun j : Tick k => ((a₀ j.1,j.2.val),s j.1 j.2.val)
  let I := (PanelLog F × ℕ) × Mem ℕ
  have g := pay_scatter (a:=v) (T:=fun j => U j.1)
    (show Fixed F (fun z : I => Bundle.count (lastCard z.1.1 z.1.2).1) by circuit)
    (show Fixed F (fun z : I × ℕ => (lastCard z.1.1.1 z.1.1.2).2 z.2) by circuit)
    (show Fixed F (fun z : I × ℕ => Bundle.name (lastCard z.1.1.1 z.1.1.2).1 z.2+2) by circuit)
    Fixed.var.snd (fun _ => u _) (fun j => h j.1 _ j.2.isLt)
  exact (Paid.input.pair g).thenFixed (show Fixed F
    (fun z : I × Mem ℕ => store z.2 (rawPivot z.1.1.1.1 z.1.1.2) 1) by circuit)
    (fun _ => u _)

end NR15.Flag.Ordered.Bottom.Pass.Sight
