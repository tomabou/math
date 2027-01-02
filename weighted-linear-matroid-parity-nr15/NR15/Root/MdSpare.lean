import NR15.Root.MdShield
import NR53.InitLabPeriodIdlePivots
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
open Finset NR53.Contacts.Remap NR15.Root.Needles NR53.Postorder.Split NR53.Repair.Actual.Forest
open NR53.Front (Pile)
open NR53.Phys.Reader.Collect NR53.Branched.Reduce
open scoped Classical

theorem duplicate {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    (j : z.old.2.1.1 = z.width)
    (e : Splice.Sound z.width (z.answer.1.2,D,p₀))
    (s : Preserved z.width (firstAt z) (lastAt z) (clean z.width (firstAt z) ∅)) :
    Splice.Sound z.width (z.old,D,p₀) := by
  have a (k : ℕ) (u : k < z.old.1) := s.same k ⟨u,fun _ _ => id⟩
  refine ⟨j,e.blocks.rename id (fun k d => (a k d).pin),?_⟩
  intro k h o l r i u w y
  have t : o < z.old.1 := r.trans_le (e.blocks.upper h)
  have r' : i < z.width := (show i < z.old.2.1.1 from u).trans_eq j
  have b : (z.old.2.1.2 o).1 = (z.answer.1.2.2.1.2 o).1 := (a o t).pin
  have c : z.old.2.2 o i = z.answer.1.2.2.2 o i := (a o t).col ⟨i,r'⟩
  change p₀ (k*z.old.2.1.1+i) = o
  rw [j]
  exact e.tracks k h o l r i r' (b ▸ (show i ≠ (z.old.2.1.2 o).1 from w))
    (c ▸ (show z.old.2.2 o i ≠ 0 from y))

theorem still {D : Postorder.Split.Table}
    (h : Nearby δ z.job.refreshed D)
    (v : Weave.Shadow δ z.job.1 δ z.job.refreshed)
    (e : Runs.Blocks z.old.1 (fun k => (z.old.2.1.2 k).1) D) :
    Nearby δ z.old D := by
  intro i a
  apply le_trans _ (h i a)
  apply card_le_card
  intro k w
  obtain ⟨q,f,g⟩ := mem_filter.mp w
  apply mem_filter.mpr
  refine ⟨q,?_⟩
  have t : Old.area z.width z.old (Runs.tip D k) =
      Old.area z.width z.job.refreshed (Runs.tip D k) := (v.2 _ (e.room (mem_range.mp q))).area
  rw [← t]
  exact ⟨f,g⟩

variable {D : Postorder.Split.Table} {p₀ : Mem ℕ}
theorem spare (v : Wave.Ready z true d r ρ π₀ τ δ T E M ∅ []) (q : Ripe d)
    (w : Weave.Rated z.width z.old d.zone π₀) (en : Partners d.zone)
    (c : Bands.Compact z.width z.board.2.1 z.old)
    (p : Peel.Padded z.width z.old) (s : Splice.Sound z.width (z.old,D,p₀)) :
    Wave.Eligible z (decorate z.width z.job.1 D p₀).columns (D.1+1) [] ∧
    (Flip.build z.flipArg).2.1.1 = 0 ∧
    Splice.Sound z.width (z.old,z.notes,z.mapAt) ∧ Nearby δ z.old z.notes := by
  have b := v.tape.clean.build
  have h₀ := b.good.sound.empty
  have a : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (M.C (term F (([] : List (Fin z.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin z.width)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ d.zone E 1 := by
    exact ⟨[],by simp,fun i => by simp,b.confined.one.symm⟩
  have k : z.job.1 = z.old := by
    change boundPacket z.width z.old = _
    unfold boundPacket
    rw [← show z.old.2.1.1 = z.width from s.width]
  have t := qualify v q en h₀ a h ch (D:=D) (p₀:=p₀) (by rwa [k]) (by rwa [k])
    (by rwa [k]) (Z:=[]) (by simp) (fun i => by simp)
  refine ⟨t,v.pivots (Z:=[]) (fun i => by simp) (by simp),?_⟩
  obtain ⟨r',φ,Z,q,T₁,E₁,C,B,g,e,_⟩ := v.act h₀ a h ch
  have m (i : Fin z.width) : i ∈ Z ↔ i ∈ (∅ : Set (Fin z.width)) :=
    (g.reversal.mask ch i).trans ⟨And.right,fun y => ⟨v.contained y,y⟩⟩
  have l : Z = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i => (m i).mp)
  subst Z
  have u₀ : Upper.Attached z.job (Equiv.refl (Fin z.width)) true d ρ π₀ τ (signs δ) T E M ∅ :=
    v.attached
  have play : Played (orderTag z.width z.answer.1.2) d.zone (twist ([]++[]) π₀) := by
    refine ⟨z.job,Equiv.refl (Fin z.width),rfl,?_,?_⟩
    · intro i r
      erw [u₀.readable.initial d.zone i r]
      simp [twist]
    intro o h
    exact shown_upper g.saved.taped (Nat.zero_le _) (by rwa [zero_add,← u₀.length])
  have f := before v w e.tape (rated e.tape e.length play) (fun i => congrFun e.fees i) m
  have old := duplicate s.width (publish t) f
  have y := shadow v h₀ a h ch (Z₀:=[]) (by simp) m
  have oo := sparse t y
  rw [show Bands.colors z.width z.board.2.1 = δ from funext v.values.color,
    show switched δ ([]++[]) = δ by funext i;simp [switched]] at y
  rw [show switched δ ([]++[]) = δ by funext i;simp [switched]] at oo
  exact ⟨old,still oo y old.blocks⟩
end

end NR15.Root.Labels
