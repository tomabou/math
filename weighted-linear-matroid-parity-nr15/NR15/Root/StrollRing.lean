import NR15.Root.StrollEvent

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

theorem ring (choice : (showing).2.1.2 = true) :
    ∃ b : Place I F, (act δ J).Runs ((v,a.c),a.d,showing) (b.c,b.d) fee ∧
      Good K h ρ ι χ U W N permit v b ∧
      Event K h ρ ι χ U W v a b count ink := by
  have top := peek_top w y₁ u
  rw [ite_eq_left choice] at top
  obtain ⟨x,hx,key⟩ := top
  have b := billed w y₁ u
  have t := w.rack.packed.fits u
  obtain ⟨s,l,z,y,p⟩ := (y₁.thin u.inside).office.order b t.size
    (u.yard.sub u.inside u.all) (in_hand w y₁ u) u.rank hx
  let d' := Marks.add (pop a.c) v.2.1 (ι x) s a.d
  let a' : Place I F := ⟨a.S \ (A₁),R₁,V₁,H₁,a.e,a.g,pop a.c,d',a.p,a.q⟩
  have r := pop_out w u
  have f := pop_flow w.rack u
  have h₁ : 0 < count := b.pos
  have h₂ : Motion h χ v.1.2 a a' count ink := by
    have d := terminals (d₀:=a.d) y p (f.weaken (show 1 ≤ count from h₁) (Nat.zero_le _))
    exact ⟨⟨d.flow.weaken (by omega) le_rfl,d.past,d.size.trans (Nat.add_le_add_left
      (by omega : count ≤ 2*count) _),d.black,
      d.count.trans (Nat.add_le_add_left (by omega : count ≤ 2*count) _)⟩,
      Decay.retire u r.packed.surface.toFile,sdiff_subset,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

  refine ⟨a',?_,⟨r,Clear.next y r t.size (w.clear.keep f),h₂.time w.time⟩,
    h₂,spent_pop w.rack u,h₁,⟨(peek_size w y₁ u).symm,(peek_ink w y₁ u).symm⟩,.inr ⟨_,_,_,_,(sdiff_union_of_subset u.inside).symm,t,y,rfl⟩⟩
  have a₀ := charge (h:=h) b
  refine run_act (by omega) ?_
  rw [ite_eq_left choice]
  change (memo F).Runs ((v,pop a.c),a.d,showing) (pop a.c,Marks.add _ _ _ _ _) _
  rw [←key] at z ⊢
  exact run_memo ((Cargo.order F).mono z (by omega)) (by have := b.base;omega)

end NR15.Root.Stroll
