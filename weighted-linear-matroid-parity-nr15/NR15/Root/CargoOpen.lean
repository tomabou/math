import NR15.Root.CargoLower
import NR15.Root.CargoUpper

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
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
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

structure Open (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (W Q : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (ε : ℝ) (X r : ℕ) (v : Desk F) : Prop where
  office : Office K h ρ ι χ W Q v
  scale : Capacity ε X r v
  base : Base ι χ v.1.2 v.1.1.2 (Port.base v.1.1.1) permit
  room : v.1.2 ≤ N
  small : (dark χ Q).card ≤ r

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
    (u : Open K h ρ ι χ W Q N permit ε X r v)
    (f₀ : Fits K h S U W V e Q)
    (p : tick c + Q.card < cap c)
include w u f₀ p

omit w f₀ p in
theorem Open.thin (b : S ⊆ Q) :
    Open K h ρ ι χ W S N permit ε X r v :=
  ⟨u.office.thin b,u.scale,u.base,u.room,
    (card_le_card (show dark χ S ⊆ dark χ Q from filter_subset_filter _ b)).trans u.small⟩

omit w p in
theorem Open.capped (l : Q.Nonempty) : Capped ε X r v χ Q :=
  ⟨u.scale,(card_le_card f₀.size).trans_lt u.office.large,u.small,l⟩

theorem Rack.send (r₀ : TF.Sound F J) (δ : 0 < ε)
    (a : Section.Cert K h q) (ink : Flag.M1.Tint χ (fun _ => 0) q)
    (l : Flag.Spells ι q j₀) (b : q.axes = Q) :
    ∃ c' e' g' G, (Cargo.send δ J).Runs ((v,j₀),c) c' (bid v.1.2 X χ Q) ∧
      Sent K h ρ ι χ N permit v e e' g g' c c' q G p₀ q₀ := by
  have t := u.capped f₀ (b ▸ (show q.axes.Nonempty from ⟨_,a.atPin⟩))
  cases q with
  | first A x f =>
    change A = Q at b;subst A
    exact w.upper u.office t f₀ p r₀ δ a ink l u.room u.base
  | second A x =>
    change A = Q at b;subst A
    exact w.lower u.office t f₀ p J δ a l

omit u p in
theorem Rack.part (d : q.axes ⊆ Q) (a : Section.Cert K h q) :
    Fits K h S U W V e q.axes := by
  have y : S ∪ q.axes ⊆ S ∪ Q := union_subset_union (Subset.refl _) d
  refine ⟨f₀.yard.sub y ?_,f₀.free.mono_left y,f₀.off.mono_right d,
    d.trans f₀.size,fun _ r _ b _ t => f₀.wall _ r _ b _ (d t)⟩
  intro i h j t
  exact mem_union.mpr ((mem_union.mp h).imp (fun p => w.packed.surface.yard.all _ p _ t)
    (fun m => a.closed _ m _ t))

end NR15.Root.Cargo
