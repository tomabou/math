import NR15.Root.CargoSent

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
variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
include w
local notation "small" => Prod.snd (Prod.fst v)
local notation "fac" => Prod.fst (Prod.fst (Prod.fst v))
local notation "lot" => Prod.snd (Prod.fst (Prod.fst v))

variable (u : Office K h ρ ι χ W Q v) (d₀ : Capped ε X r v χ Q)
    (f₀ : Fits K h S U W V e Q)
    (p : tick c + Q.card < cap c)
include u d₀ f₀ p
local notation "Z" => TF.scale (small)
local notation "rateAt" => bid (small) X χ Q

theorem Rack.upper (r₀ : TF.Sound F J) (δ : 0 < ε)
    (a : Section.Cert K h (.first Q x f))
    (ink : Flag.M1.Tint χ (fun _ => 0) (.first Q x f))
    (l : Flag.Spells ι (.first Q x f) j₀)
    (r₁ : v.1.2 ≤ N)
    (d₁ : Base ι χ v.1.2 v.1.1.2 (Port.base v.1.1.1) permit) :
    ∃ c' e' g' G, (send δ J).Runs ((v,j₀),c) c' (rateAt) ∧
      Sent K h ρ ι χ N permit v e e' g g' c c' (.first Q x f) G p₀ q₀ := by
  rcases j₀ with ⟨s,q,t,l₀⟩
  rcases l with ⟨g₁,rfl,rfl,g₂⟩
  have k : Vault.Pointed ι Q s := ⟨u.bij.mono f₀.size,g₁⟩
  have y := f₀.yard.sub (show Q ⊆ S ∪ Q from subset_union_right)
    (show AllOrNone h Q from a.closed)
  obtain ⟨y₀,L,u₀,line,sz⟩ := u.weave d₀ f₀.size y k δ r₀ w.packed.surface.rank a ink g₂
  have hue := u.color _ (f₀.size (show x ∈ Q from a.atPin))
  have size : Display.width (Wires.len y₀.1) (χ x) ≤ Q.card := by
    rw [Display.width]
    have := sz.len
    split <;> omega
  have b := w.packed.layout.short
  have h₀ := w.cache
  obtain ⟨i,q',j,g₀,r⟩ := h₀
  obtain ⟨added,ready⟩ := line.expose (Y:=book c) (e:=e) (r:=g) b
    ((Nat.add_le_add_left size _).trans_lt p) r (up (wire:=y₀) sz r₁) d₁
  let l₁ : Label F := (s,true,ι x,l₀)
  have t₀ := run_top (c:=c) rfl u₀ (pen_fee d₀ sz c) (by
    change Display.width (Wires.len y₀.1) (v.2.1 (ι x))+1 ≤ _
    rw [hue]
    exact (Nat.succ_le_succ size).trans d₀.base)

  dsimp only [top,upperIn] at t₀
  rw [hue] at t₀
  exact ⟨_,_,_,_,t₀,_,_,_,_,rfl,added,size,relay_charge line b sz,
    _,Nat.add_le_add_right q' _,_,Nat.add_le_add_right g₀ _,ready⟩

end NR15.Root.Cargo
