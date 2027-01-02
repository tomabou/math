import NR15.Tier.KfTemplate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}


structure Outside (L : Set (Fin n)) (s : Fin n → Bool) (pin : Fin n → Fin n) : Prop where
  closed : ∀ i ∉ L, pin i ∉ L
  fixed : ∀ i ∉ L, pin (pin i) = pin i
  pair : ∀ j ∉ L, pin j = j → ∃ i ∉ L, pin i = j ∧ i ≠ j ∧
    ∀ k ∉ L, pin k = j → k = j ∨ k = i
  tips : ∀ i ∉ L, s i = true → pin i ≠ i

theorem fixed_real (b : α.Pairs (Refill.localName root))
    (h : i ∈ α.zone) : root (root i) = root i := by
  induction α with
  | void => exact h.elim
  | pair j k =>
    obtain ⟨e,g,_⟩ := b
    have t : root i = j := (show i = j ∨ i = k from h).elim
      (fun p => p.symm ▸ e) (fun p => p.symm ▸ g)
    rw [t,e]
  | merge _ _ h₁ h₂ =>
    exact (show _ ∨ _ from h).elim (h₁ b.1) (h₂ b.2)
  | stretchBy _ _ k => exact k b h

theorem fixed_upper (a : Upper.Build r c ρ π f σ P A₀) (b : Refill.Labels root ρ c)
    (h : i ∈ c.zone) : root (root i) = root i := by
  induction a with
  | real => exact fixed_real b h
  | cut _ e g _ _ =>
    rw [Refill.same_hidden b h, g i h, Refill.same_hidden b e, g _ e]
  | merge _ _ _ h₁ h₂ =>
    exact (show _ ∨ _ from h).elim (h₁ b.1) (h₂ b.2)
  | raise _ _ _ _ _ _ _ _ _ t => exact t b h
  | adjust _ _ e t => exact t (b.congr (fun i m => (e i m).2.2.2.symm)) h

theorem Outside.partition (d : Outside c.zone s pin)
    (a : Upper.Build r c ρ π f (signs s) P A₀) (b : Refill.Labels root ρ c)
    (l : c.FitsLeaves π (signs s)) (e : ∀ i ∈ c.zone, pin i = root i) :
    ∃ base : Rescan.Period.Partition n, base.pin = pin ∧ base.Slender s ∧ Refill.Labels base.pin ρ c := by
  have q : Refill.Labels pin ρ c := by
    refine (upper_part b).2 pin e ?_
    intro i h j g
    by_contra z
    exact d.closed j z ((g.symm.trans (e i h)).symm ▸ b.inside a h)
  have t := upper_template a q l (s:=s) (fun _ _ => rfl)
  have z : Template Set.univ pin s := by
    intro j _ m
    by_cases r : j ∈ c.zone
    · exact t _ r m
    obtain ⟨i,_,p,u,v⟩ := d.pair j r m
    refine ⟨⟨i,p,u⟩,fun _ => ⟨j,i,fun k w => v k ?_ w⟩⟩
    exact fun e => r ((show pin k = j from w) ▸ q.inside a e)
  have x : ∀ i, pin (pin i) = pin i := fun i =>
    if h : i ∈ c.zone then fixed_upper a q h else d.fixed _ h
  exact ⟨⟨pin,x,fun i m => (z i trivial m).1⟩,rfl,fun i m => (z i trivial m).2,q⟩

theorem joined_pin (b : Refill.Labels root ρ c)
    (e : ∀ i ∈ c.zone, pin i = root i) (off : ∀ i ∉ c.zone, root i = i)
    (p : root i = root j) : pin i = pin j := by
  by_cases h : i ∈ c.zone
  · exact (e i h).trans (p.trans (e j ((upper_part b).1 _ h _ p)).symm)
  have m := fun g : j ∈ c.zone => h ((upper_part b).1 _ g _ p.symm)
  exact congrArg pin ((off _ h).symm.trans (p.trans (off _ m)))

end NR53.Recovery.Mid.Fir

