import NR15.Root.StrollRing

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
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

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Place I F}

variable (w : Good K h ρ ι χ U W N permit v a)
    (y₁ : Cargo.Open K h ρ ι χ W a.S N permit ε X r v)
    (u : Hall.Last K h ρ a.S U a.R a.V a.H a.e i)
include w u
local notation "A₁" => Role.area (Place.e a i)
local notation "V₁" => below (Place.e a) (A₁) (Place.V a)
local notation "R₁" => below (Place.e a) (A₁) (Place.R a)
local notation "H₁" => below (Place.e a) (A₁) (Place.H a)
local notation "k₁" => Place.c a


include y₁
local notation "showing" => peek v (k₁)

local notation "count" => Finset.card (A₁)
local notation "ink" => Finset.card (rich h χ (A₁))
local notation "fee" => touched (k₁) + work (Prod.snd (Prod.fst v)) X count ink


variable (y₀ : TF.Sound F J)
include y₀
theorem cut (choice : (showing).2.1.2 ≠ true) :
    ∃ b : Place I F, (act δ J).Runs ((v,a.c),a.d,showing) (b.c,b.d) fee ∧
      Good K h ρ ι χ U W N permit v b ∧
      Event K h ρ ι χ U W v a b count ink := by
  have top := peek_top w y₁ u
  rw [ite_eq_right choice] at top
  have b := billed w y₁ u
  have t := w.rack.packed.fits u
  have r₁ := pop_out w u
  have d : tick (pop a.c) + count < cap (pop a.c) := time_top w u
  obtain ⟨c',R',V',H',e',g',z,y,f,p⟩ :=
    r₁.divide (y₁.thin u.inside) t d y₀ δ u.all (in_hand w y₁ u) (active u)
  rw [sdiff_union_of_subset u.inside] at y
  let a' : Place I F := ⟨a.S,R',V',H',e',g',c',a.d,a.p+count,a.q+(dark χ (A₁)).card⟩
  have h₁ : 0 < count := b.pos
  have f₁ : Flow v.1.2 a.c c' (2*count) ink :=
    ((pop_flow w.rack u).trans f).weaken (by omega) (by omega)

  have h₂ : Motion h χ v.1.2 a a' count ink :=
    ⟨.keep f₁,Decay.divided u r₁.packed.surface.toFile y.packed.surface.toFile p top,
      Subset.refl _,le_rfl,Nat.add_le_add_left dark_le _⟩
  refine ⟨a',?_,⟨y,w.clear.keep f₁,h₂.time w.time⟩,
    h₂,(spent_pop w.rack u).trans (card_le_card (later f)),h₁,⟨(peek_size w y₁ u).symm,(peek_ink w y₁ u).symm⟩,.inl ⟨rfl,rfl⟩⟩
  have a₀ := charge (h:=h) b
  refine run_act (by omega) ?_
  rw [ite_eq_right choice]
  exact run_split ((Cargo.divide δ J).mono z (by omega))

theorem next (δ : 0 < ε) :
    ∃ b : Place I F, (act δ J).Runs ((v,a.c),a.d,showing) (b.c,b.d) fee ∧
      Good K h ρ ι χ U W N permit v b ∧
      Event K h ρ ι χ U W v a b count ink := by
  by_cases k : (showing).2.1.2 = true
  · exact ring w y₁ u k
  exact cut w y₁ u y₀ k

end NR15.Root.Stroll
