import NR15.Root.CargoSend

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X p r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {a : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}

def Sent (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (N : ℕ) (permit : ℕ → Finset I → Prop) (v : Desk F)
    (e e' : ℕ → Role I F) (g g' : ℕ → ℕ) (c c' : Canvas F)
    (q : Section I F) (G : Finset ℕ) (p₀ q₀ : ℕ) :=
  ∃ n places labels z,
    c' = nextAt c n (push (panel c) (book c) n places labels) z ∧
    Added K h ρ ι χ v.1.2 (notes c) z (panel c) (book c) (tick c) (cap c)
      n e e' g g' (crop q) G places labels ∧
    n ≤ q.axes.card ∧
    load c' ≤ load c + 3*(rich h χ q.axes).card ∧
    Budgeted ι χ N permit v c' (p₀+q.axes.card) (q₀+(dark χ q.axes).card)

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
include w
local notation "small" => Prod.snd (Prod.fst v)
local notation "fac" => Prod.fst (Prod.fst (Prod.fst v))
local notation "lot" => Prod.snd (Prod.fst (Prod.fst v))

theorem Rack.take (u : Fits K h S U W V e q.axes)
    (a : Sent K h ρ ι χ N permit v e e' g g' c c' q G p₀ q₀) :
    Rack K h ρ ι χ (S ∪ q.axes) U W N permit v (R ∪ G) (V ∪ G) (H₀ ∪ G) e' g' c'
      (p₀+q.axes.card) (q₀+(dark χ q.axes).card) ∧
    Flow (small) c c' q.axes.card (rich h χ q.axes).card ∧
    (∀ i ∈ R, e' i = e i) ∧ Pack K h ρ (crop q) G e' := by
  obtain ⟨n,p,l,z,rfl,d,t,b,y⟩ := a
  have f : Fits K h S U W V e (crop q).axes := by rwa [crop_axes]
  have x := w.append d f y
  rw [crop_axes] at x
  exact ⟨x,w.flow d t b,fun _ k => d.agree _ (w.packed.size _ k),d.pack⟩

end NR15.Root.Cargo
