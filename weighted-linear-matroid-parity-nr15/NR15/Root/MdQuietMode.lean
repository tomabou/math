import NR15.Root.MdClipping
import NR15.Tier.TlJournal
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

open NR15.Root.Pivot NR15.Root.Slice NR15.Root.Needles
open NR53.Phys.Reader.Collect NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Repair.Actual.Middle.Veil.Release
open NR53.Front (Pile)
open Finset NR53.Skew
theorem priorVote (e : Wave.Ready z true d r ρ π₀ τ δ T E M Δ₀ W)
    (Y : Set (Fin z.width))
    (subset : Δ₀ ⊆ Y)
    (g : Initial (firstAt z) z.width (clean z.width (firstAt z) Y))
    (w : Upper.Kept (orderTag z.width z.answer.1.2).Known true 0 d φ
      (twist (Z₀++W) π₀) q (signs (switched δ (Z₀++W))) T₁ E₁)
    (g₁ : Weave.Rated z.width z.answer.1.2 d.zone (twist (Z₀++W) π₀))
    (y : ∀ i : Fin z.width, z.raised i.val = twist (Z₀++W) π₀ i)
    (m : ∀ i, i ∈ Z₀ ↔ i ∈ Δ₀) :
    Preserved z.width (firstAt z) (lastAt z) (clean z.width (firstAt z) Y) := by
  let a := firstAt z
  let a' := lastAt z
  have num : a.count = d.nodes := e.length
  have num' : a'.count = d.nodes := e.length
  have m₀ (i) (_ : i ∈ d.zone) : a.table.2 i.val = π₀ i := e.fees i
  have m₁ (i) (_ : i ∈ d.zone) : a'.table.2 i.val = twist (Z₀++W) π₀ i := y i
  have t := g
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
  refine retain u f t (fun _ h i a b => h.2 i a (subset b)) ?_
  intro k h i b
  have v : i ∉ Δ₀ := fun y => h.2 i b (subset y)
  have l := span.inside k (Nat.zero_le _) h.1 i b
  have p := c.readable.initial d.zone i l
  rw [ite_eq_right v] at p
  have s : a'.table.2 i.val = π₀ i := by
    rw [m₁ _ l,twist,ite_eq_right]
    exact fun r => (List.mem_append.mp r).elim
      (fun q => v ((m _).mp q)) (fun q => e.outside _ q l)
  exact ⟨p.trans s.symm,(m₀ _ l).trans s.symm⟩


theorem inactive (u : Upper.Display true d ρ π₀ τ (signs δ) T E M)
    (h : Upper.Reversal d ρ φ π₀ τ (signs δ) E M 0 0 t₀ [] [] q T₁ E₁ C B) :
    forestForm C E₁ = forestForm M E := by
  have v : Spin.physical (B.plus (forestForm C E₁)) = Spin.physical (forestForm M E) :=
    empty_matrix h.pivoted
  apply form_ext
  intro i j
  have e : B.val (axis F i) (axis F j) + (forestForm C E₁).val (axis F i) (axis F j) =
      (forestForm M E).val (axis F i) (axis F j) := congrArg (fun K => K i j) v
  by_cases t : B.val (axis F i) (axis F j) = 0
  · rwa [t,zero_add] at e
  have w := h.residue.whereAt i j t
  exact (h.display.off w).trans (u.off w).symm

variable {Y : Set (Fin z.width)}
theorem remain (e : Wave.Ready z true d r ρ π₀ τ δ T E M ∅ [])
    (g : Initial (firstAt z) z.width (clean z.width (firstAt z) Y))
    (w : Upper.Kept (orderTag z.width z.answer.1.2).Known true 0 d φ
      (twist ([]++[]) π₀) q (signs (switched δ ([]++[]))) T₁ E₁)
    (g₁ : Weave.Rated z.width z.answer.1.2 d.zone (twist ([]++[]) π₀))
    (y : ∀ i : Fin z.width, z.raised i.val = twist ([]++[]) π₀ i)
    (v : Weave.Shadow δ z.old δ z.answer.1.2) :
    Same z.width z.old z.answer.1.2 (fun i => i ∈ Y) z.board.2.1 z.board.2.1 := by
  have p := priorVote e Y (Set.empty_subset _) g w g₁ y (Z₀:=[]) (fun i => by simp)
  have b (k : ℕ) (s : k < z.old.1) (h : ¬Reel.flagged z.old (fun i => i ∈ Y) k) :=
    p.same k ⟨s,fun i a b => h ⟨i,a,b⟩⟩
  exact ⟨rfl,fun k h => (v.2 _ h).area,fun k s h => (b k s h).pin,
    fun k s h => (b k s h).col,fun _ _ => rfl⟩

end

open NR15.Root.Slice NR15.Root.Pivot NR15.Root.Tidy NR15.Reel NR15.Filtered
variable {ν κ : Replace.Packet F} {b₀ : Mem Bool} {N H₀ a₀ : ℕ} {K : Matrix (Fin n) (Fin n) F}
theorem minor (e : Same n κ ν (fun i => i ∈ Z) b₀ b₀)
    (light : ∀ k < κ.1, ¬heavy n κ b₀ (Slice.sort N H₀ a₀) k → Old.area n κ k ⊆ Zᶜ) :
    lowTable κ b₀ N H₀ a₀ K = lowTable ν b₀ N H₀ a₀ K := by
  have h : ∀ k < κ.1, heavy n κ b₀ (Slice.sort N H₀ a₀) k ↔
      heavy n ν b₀ (Slice.sort N H₀ a₀) k := fun k w => by
    rw [heavy,heavy,e.zone k w]
  have v : lowTable κ b₀ N H₀ a₀ K = Tidy.backed κ b₀ N H₀ a₀ (fun i => i ∈ Z) K := by
    rw [lowTable,Tidy.backed,Slice.through,Slice.through]
    congr 2
    apply Filtered.same
    intro k t
    exact ⟨fun s => ⟨s,fun ⟨i,h,w⟩ => light k t s h w⟩,And.left⟩
  rw [v,e.table,lowTable,Tidy.backed,Slice.through,Slice.through]
  congr 2
  apply Filtered.same
  intro k t
  have t' := t.trans_eq e.count.symm
  exact ⟨And.left,fun s => ⟨s,fun ⟨i,f,q⟩ => light k t' (mt (h k t').mp s)
    ((e.zone k t').symm ▸ f) q⟩⟩

end NR15.Root.Labels
