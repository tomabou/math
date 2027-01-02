import NR15.Root.CargoLoop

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
    (u : Open K h ρ ι χ W Q N permit ε X r v)
    (f₀ : Fits K h S U W V e Q)
    (p : tick c + Q.card < cap c)
include w u f₀ p

variable {L₀ : List (Section I F)} {T₀ : Finset I}
variable (r₁ : TF.Sound F J) (δ₀ : 0 < ε)
include r₁ δ₀

theorem Rack.walk (a : OrderedParts K h n Q L₀ T₀)
    (k : Written ι A i L₀) (ink : Flag.M1.Toned χ (fun _ => 0) L₀)
    (final : T₀ = ∅) :
    ∃ c' R' V' H' e' g',
      Job.Path (advance δ₀ J) enabled (start v A i c) (start v A A.1 c')
        (bid v.1.2 X χ Q) L₀.length ∧
      Rack K h ρ ι χ (S ∪ Q) U W N permit v R' V' H' e' g' c'
        (p₀+Q.card) (q₀+(dark χ Q).card) ∧
      Flow v.1.2 c c' Q.card (rich h χ Q).card ∧
      Successor h n R V V' e e' := by
  induction a generalizing S R V H₀ e g c p₀ q₀ i with
  | nil =>
    subst_vars
    cases k
    refine ⟨c,R,V,H₀,e,g,?_,?_,?_,Successor.refl ..⟩
    · simp only [bid,tariff,Spine.dark,filter_empty,card_empty,mul_zero,add_zero,List.length_nil]
      exact .nil _
    · simp only [union_empty,Spine.dark,filter_empty,card_empty,add_zero]
      exact w
    rw [show rich h χ ∅ = ∅ by simp [rich],card_empty]
    exact .refl w.packed.layout.short

  | @cons q T Q l a d b use later rest ih =>
    cases k with
    | cons i₀ spell tail =>
      have t := w.part f₀ d a
      have p₁ : tick c + q.axes.card < cap c :=
        (Nat.add_le_add_left (card_le_card d) _).trans_lt p
      obtain ⟨y,e₁,g₁,Y,x,z⟩ := w.send (u.thin d) t p₁ r₁ δ₀ a
        (ink _ List.mem_cons_self) spell rfl
      obtain ⟨v₁,o,later₀,m₀⟩ := w.take t z
      have f₁ := w.tail f₀ d later z
      have a₀ : q.axes.card + (Q \ q.axes).card = Q.card :=
        by rw [card_sdiff_of_subset d,Nat.add_sub_of_le (card_le_card d)]
      have p₂ : tick y + (Q \ q.axes).card < cap y := by
        rw [o.cap]
        have := o.steps
        omega
      have n' : Flag.M1.Toned χ (fun _ => 0) l := fun _ t => ink _ (List.mem_cons_of_mem _ t)
      obtain ⟨c',R',V',H',e',g',h',v',o',a'⟩ :=
        ih v₁ (u.thin sdiff_subset) f₁ p₂ tail n' final
      refine ⟨c',R',V',H',e',g',?_,?_,?_,?_⟩
      · rw [←tariff_split d,List.length_cons]
        exact .more (decide_eq_true i₀) (run_advance x) h'
      · have h : dark χ q.axes ⊆ dark χ Q := filter_subset_filter _ d
        have q₁ : dark χ (Q \ q.axes) = dark χ Q \ dark χ q.axes := by
          ext; simp only [Spine.dark,mem_filter,mem_sdiff]; tauto
        rw [union_assoc,union_sdiff_of_subset d,add_assoc,a₀,add_assoc,q₁,
          card_sdiff_of_subset h,Nat.add_sub_of_le (card_le_card h)] at v'
        exact v'
      · have r₀ := o.trans o'
        rw [a₀,rich_split d] at r₀
        exact r₀
      exact a'.prepend subset_union_right subset_union_left later₀ a b m₀

end NR15.Root.Cargo
