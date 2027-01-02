import NR15.Root.CargoCanvas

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
variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
include w
local notation "small" => Prod.snd (Prod.fst v)
local notation "fac" => Prod.fst (Prod.fst (Prod.fst v))
local notation "lot" => Prod.snd (Prod.fst (Prod.fst v))

theorem Rack.grow (a : p₀ ≤ p₁) (b : q₀ ≤ q₁) :
    Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₁ q₁ := by
  obtain ⟨i,p,j,q,h⟩ := w.cache
  exact ⟨w.packed,i,p.trans a,j,q.trans b,h⟩

omit w in
def nextAt (c : Canvas F) (n : ℕ) (u : Gate.Board × Display.Cards F) (z : Notes F) :=
  draw u.1 u.2 z (Pile.append (deck c) (mass c) n u.2) (tick c + n) (cap c)

variable {labels : ℕ → Display.Card F}
    (v₀ : Added K h ρ ι χ v.1.2 (notes c) z (panel c) (book c) (tick c) (cap c)
      n e e' g g' q G' places labels)
include v₀
local notation "out" => nextAt c n (push (panel c) (book c) n places labels) z

theorem Rack.append (u : Fits K h S U W V e q.axes)
    (b : Budgeted ι χ N permit v (out) p₁ q₁) :
    Rack K h ρ ι χ (S ∪ q.axes) U W N permit v
      (R ∪ G') (V ∪ G') (H₀ ∪ G') e' g' (out) p₁ q₁ :=
  ⟨w.packed.extend v₀ u,b⟩

theorem Rack.flow (a : n ≤ p₁)
    (b : charge (Display.grow (panel c) n places) ≤ load c + 3*q₁) :
    Flow (small) c (out) p₁ q₁ :=
  ⟨w.packed.extended v₀,Nat.le_add_right _ _,rfl,Nat.add_le_add_left a _,
    Nat.add_le_add_left a _,b⟩

omit w v₀ in
theorem up (s : Carrier.Sized χ S wire.1 (TF.scale m)) (y : m ≤ N) :
    Carrier.Sized χ S wire.1 (TF.scale N) := by
  have t : TF.scale m ≤ TF.scale N :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (logFactor_mono (Nat.succ_le_succ y)) _)
  exact ⟨s.len,s.black,s.full.trans (Nat.mul_le_mul_left _ t),
    s.tiny.trans (Nat.mul_le_mul_left _ t)⟩

omit v₀ in
theorem Rack.stop (p : (deck c).1.1 = 0) : S = ∅ :=
  w.packed.stop p

end NR15.Root.Cargo
