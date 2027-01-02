import NR15.Root.MdInitial
import NR15.Root.MdNearby
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Phys NR53.Wedge.Recover NR53.Branched.Restitch
section
variable {z : Wave F} [NeZero z.width]
  {r ρ φ : Fin z.width → Fin z.width} {d : Upper (Fin z.width)}
  {π₀ τ q : Fin z.width → ℤ} {δ : Fin z.width → Bool}
  {Δ₀ : Set (Fin z.width)} {Z₀ W : List (Fin z.width)} {w b₀ : ℤ}
  {T T₁ : FamilyOut F (Fin z.width)}
  {M C B : Form F (Fin z.width → F)}
  {E E₁ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
  {t₀ y₀ : Ext F (Fin z.width → F)}
abbrev firstAt (z : Wave F) := proxy z.1.1 z.old
abbrev lastAt (z : Wave F) := proxy z.answer.1.1 z.answer.1.2

theorem before (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (g : Weave.Rated z.width z.old d.zone π₀)
    (w : Upper.Kept (orderTag z.width z.answer.1.2).Known true 0 d φ
      (twist (Z₀++W) π₀) q (signs (switched δ (Z₀++W))) T₁ E₁)
    (g₁ : Weave.Rated z.width z.answer.1.2 d.zone (twist (Z₀++W) π₀))
    (y : ∀ i : Fin z.width, z.raised i.val = twist (Z₀++W) π₀ i)
    (m : ∀ i, i ∈ Z₀ ↔ i ∈ Δ₀) :
    Preserved z.width (firstAt z) (lastAt z) (clean z.width (firstAt z) Δ₀) := by
  let a := firstAt z
  let a' := lastAt z
  have num : a.count = d.nodes := e.length
  have num' : a'.count = d.nodes := e.length
  have m₀ (i) (_ : i ∈ d.zone) : a.table.2 i.val = π₀ i := e.fees i
  have m₁ (i) (_ : i ∈ d.zone) : a'.table.2 i.val = twist (Z₀++W) π₀ i := y i
  have t := supplied (x:=a) e.tape num m₀ (g _ rfl m₀) Δ₀
  have c : Upper.Attached z.job (Equiv.refl (Fin z.width)) true d ρ π₀ τ (signs δ) T E M Δ₀ :=
    e.attached
  have f := c.readable.feed c.masks
  have span : (Refill.tag a z.width).Span 0 a.count d.zone := by
    have r := e.tape.taped.span
    rw [Nat.zero_add,← num] at r
    exact r
  have u : Run a a' (z.job.session (Equiv.refl (Fin z.width))) := by
    refine NR15.Laurel.build rfl (fun _ => rfl) rfl ?_ ?_ span (g₁ _ rfl m₁) f
    · intro k h
      exact laws (x:=a) e.tape.taped (by intro i w;omega) (fun i x => (m₀ i x).symm)
        (Nat.zero_le _) (by rw [Nat.zero_add,← num];exact h)
    intro k h
    exact laws (x:=a') w.taped (by intro i w;omega) (fun i x => (m₁ i x).symm)
      (Nat.zero_le _) (by rw [Nat.zero_add,← num'];exact h)
  refine retain u f t (fun _ h => h.2) ?_
  intro k h i b
  have v := h.2 i b
  have l := span.inside k (Nat.zero_le _) h.1 i b
  have p := c.readable.initial d.zone i l
  rw [ite_eq_right v] at p
  have s : a'.table.2 i.val = π₀ i := by
    rw [m₁ _ l,twist,ite_eq_right]
    exact fun r => (List.mem_append.mp r).elim
      (fun q => v ((m _).mp q)) (fun q => e.outside _ q l)
  exact ⟨p.trans s.symm,(m₀ _ l).trans s.symm⟩

theorem shadow (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (h₀ : T w b₀ t₀ y₀) (a : w+weight τ W = 0)
    (h : vac (M.C (term F W.reverse * t₀)) ≠ 0) (ch : Chose Δ₀ d.zone E t₀)
    (u : Z₀.Nodup) (m : ∀ i, i ∈ Z₀ ↔ i ∈ Δ₀) :
    Weave.Shadow (Bands.colors z.width z.board.2.1) z.job.1
      (switched δ (Z₀++W)) z.job.refreshed := by
  have c : Upper.Attached z.job (Equiv.refl (Fin z.width)) true d ρ π₀ τ (signs δ) T E M Δ₀ :=
    e.attached
  have nz := (root_tight (c.tape.clean.build.good.sound.bound h₀).1 c.legal a h).1
  have q := c.survey h₀ nz ch u m
  rw [show Bands.colors z.width z.board.2.1 = δ from funext e.values.color]
  refine Weave.survey_shadow q rfl rfl ?_
  intro k g i r
  have l := e.tape.taped.span.inside k (Nat.zero_le _)
    (show k < 0+d.nodes by rw [Nat.zero_add,← e.length];exact g) i r
  have y : i ∉ W := fun v => e.outside _ v l
  simp only [signs,switched,List.mem_append,y,or_false,onSide,Set.mem_ofPred_eq]
  by_cases v : i ∈ Z₀ <;> cases d : δ i <;> simp [v]
end

end NR15.Root.Labels
