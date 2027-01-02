import NR15.Root.MarksShot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Marks
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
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
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

variable (a : ArmLine h ρ Q x l ι χ v.1.2 s paint)
include a
local notation "prior" => Gate.tests (Prod.fst d₀)
local notation "pad" => Gate.size (Prod.fst d₀)
local notation "nextD" => add c paint (ι x) s d₀

omit a in
theorem ends_in (p : UnitStar h x Q) (u : Q ⊆ W)
    (z : Arms h ρ Q x l) (r : i < l.length) :
    ∀ α, forkPair x l[i] α ∈ W := by
  intro α
  cases α
  · exact u ((z.all _).mp (List.getElem_mem r)).1
  exact u p.mem

variable (w : Rack K h ρ ι χ S U W N permit v R V H₀ e g c p₀ q₀)
  (u : Q ⊆ W)
include w u

theorem Clear.next (y : Clear K W ι χ v.1.2 c d₀) :
    Clear K W ι χ v.1.2 c (nextD) := by
  have v₀ : Past d₀ (nextD) := past
  have w₀ : Stride v.1.2 c d₀ c (nextD) (s.1+1) (s.1+1) := by
    have k := (Past.darker v₀).trans (Nat.add_le_add_left (card_le_card (filter_subset ..)) _)
    rw [recent,Nat.card_Ico] at k
    have p : Gate.size (nextD).1 = Gate.size d₀.1 + (s.1+1) := rfl
    rw [p,Nat.add_sub_cancel_left] at k
    exact ⟨(Flow.refl w.packed.shot.units).weaken (Nat.zero_le _) (Nat.zero_le _),v₀,
      le_rfl,k,Nat.add_le_add_left (Nat.le_succ _) _⟩
  constructor
  · intro c' d₁ D f i p
    by_cases l₀ : i < (pad)
    · exact y.ready (f.of_stride w₀) _ l₀
    obtain ⟨x,m,r⟩ := recent_end a (mem_Ico.mpr ⟨not_lt.mp l₀,p⟩)
    obtain ⟨⟨_,_,f⟩,d⟩ := f
    have q := shot w f.flow
    exact q.panel.end_tone d (ground w.packed.surface w.packed.ready) q.focus
      ((f.past.names i p).trans r) (u m)
  · intro j p
    by_cases l₀ : j < (prior)
    · rw [(v₀.tape j l₀).1]
      exact ⟨(y.small j l₀).1.trans_le v₀.size,(y.small j l₀).2.trans_le v₀.size⟩
    obtain ⟨_,_,_,d⟩ := every a (not_lt.mp l₀) p
    exact ⟨d.left,d.right⟩
  intro j p
  by_cases l₀ : j < (prior)
  · obtain ⟨Ψ,r⟩ := y.stable _ l₀
    exact ⟨Ψ,fun _ _ _ _ f => r (f.of_stride w₀)⟩
  obtain ⟨i,h,_,d⟩ := every a (not_lt.mp l₀) p
  exact ⟨_,fun _ _ _ _ f p => d.off w (ends_in a.arms.star u a.arms h) f p⟩

end NR15.Root.Marks
