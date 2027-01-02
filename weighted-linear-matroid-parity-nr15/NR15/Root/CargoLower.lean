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

theorem Rack.lower (J : Job F (TF.Request F) (Loom.Package F))
    (δ : 0 < ε) (a : UnitStar h x Q) (l : Flag.Spells ι (.second Q x) j₀) :
    ∃ c' e' g' G, (send δ J).Runs ((v,j₀),c) c' (rateAt) ∧
      Sent K h ρ ι χ N permit v e e' g g' c c' (.second Q x) G p₀ q₀ := by
  have o : Section.Cert K h (.second Q x) := a
  have k : Vault.Pointed ι Q j₀.1 := ⟨u.bij.mono f₀.size,l.1⟩
  have y := f₀.yard.sub (show Q ⊆ S ∪ Q from subset_union_right)
    (show AllOrNone h Q from o.closed)
  obtain ⟨s,D₁,r,m,t⟩ := u.order d₀ f₀.size y k w.packed.surface.rank a
  have d : (order F).Runs (v,j₀.1,j₀.2.2.1) s (rateAt) := by rw [l.2.2]; exact r
  have r₁ := run_base (δ:=δ) (J:=J) (c:=c) l.2.1 d
    (by have := d₀.base;omega)
  have b := w.packed.layout.short
  have g₀ : tick c+s.1 < cap c := by omega
  have h₀ := m.added (K:=K) (e:=e) (r:=g) (Y:=book c) (z:=notes c) b g₀
  refine ⟨_,_,_,_,r₁,_,_,_,_,?_,h₀,?_,?_,?_⟩
  · dsimp only [base,lowerIn]
    rw [l.2.2]
    rfl
  · exact (Nat.le_succ _).trans t.le
  · dsimp only [base,lowerIn]
    rw [l.2.2]
    exact arm_charge m b t
  obtain ⟨i,q,j,p,r⟩ := w.cache
  exact ⟨_,q.trans (Nat.le_add_right ..),_,p.trans (Nat.le_add_right ..),
    r.slide (Nat.add_le_add_left (Nat.le_add_right _ s.1) _)⟩

end NR15.Root.Cargo
