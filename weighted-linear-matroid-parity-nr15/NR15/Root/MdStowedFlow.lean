import NR15.Root.MdStowed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)



namespace Stowed
variable {g f : Part F n} {x : Folio F}
  {r₁ : Fin n → Fin n} {z₁ : Shelf F} {x₀ y₀ : Grid F}
  {d₀ : Upper (Fin n)} {H₀ : Form F (Fin n → F)}

variable (v : Stowed g N H a b M) (j : Part.Ready f N H a b M)
  (p₀ : Couple g f x)
  (q : Colors x.notice x.orders x.lit x.cold B D base Γ x.upper x.tape ν Δ s
    g.shape g.owner g.fees f.fees g.medium u σ)
  (mask₀ : ∀ i : Fin n, x.mask i.val = true ↔ i ∈ Δ)

include v p₀ q

theorem present (g₁ : I) : ∃ i ∈ B.area g₁, x.lit i.val = true := by
  obtain ⟨_,_,t,v⟩ := q.maps.sync.hit g₁
  obtain ⟨i,h,d⟩ := ((‹Stowed g N H a b M›.deep) t).2
  rw [p₀.lit]
  exact ⟨i,(v.zone i).mpr h,d⟩

theorem light_after : Modest n H s := q.modest (by rw [p₀.lit]; exact v.modest)

include j mask₀

theorem together :
    Rank.Together n N H (b+1) M x g.piles f.piles := by
  have y : x.width = n := by
    unfold Folio.width
    rw [p₀.lower]; exact j.tray.bound.sound.width
  have u₁ := v.modest
  have u₂ := compact j
  rw [← p₀.lit] at u₁
  rw [← p₀.cold] at u₂
  have h := present v p₀ q
  have u₃ := q.modest u₁
  have count := plan_busy q mask₀ h u₁ u₂ u₃
  let new := fun k => if e : k < n then s ⟨k,e⟩ else false
  have col : Bands.colors n new = s := by
    funext i; simp [Bands.colors,new,i.isLt]
  apply Rank.together (r₁:=new) (d₁₀:=g.cuts) (d₂:=f.cuts) (md:=g.index) (me:=f.index)
    q.maps y _ _ _ _ h _ _ count q.high q.low _ _ (v.data).2 (Cargo.data j).2
  · rw [p₀.upper,p₀.lit]; exact v.permit.toLayout
  · rw [p₀.lower,p₀.cold]; exact j.tray.permit.toLayout
  · rw [p₀.upper,p₀.lit]; exact v.cpt
  · rw [p₀.lower,p₀.cold]; exact j.tray.cpt
  · intro i h
    rw [show new i.val = s i from congrFun col _]
    exact q.paint.marked _ ((mask₀ _).mp h)
  · rw [col]; exact q.paint.heights
  · rw [p₀.upper];exact (v.data).1
  · rw [p₀.lower];exact (Cargo.data j).1

theorem amounts :
    x.raw.plan.1 ≤ 64*n ∧ x.raw.plan.1 + 1 ≤ H*H - lights s := by
  apply plan_amount q mask₀ (present v p₀ q) _ _ (light_after v p₀ q)
    (together v j p₀ q mask₀)
  · rw [p₀.lit]; exact v.modest
  rw [p₀.cold]; exact compact j


omit mask₀
theorem budget_nodes (n₀ : 2 ≤ n) : ν.1 ≤ 10*n := by
  rw [q.paint.total,p₀.upper,p₀.lower]
  have := v.long
  have := Cargo.long j
  omega

theorem low_distinct :
    ∀ y < ν.1, ∀ z < ν.1, y ≠ z → Old.area n ν y = Old.area n ν z →
      s (Old.pin n ν y) = s (Old.pin n ν z) → big (Slice.sort N H a) s (Old.area n ν y) := by
  apply q.short
  · rw [p₀.lit]
    exact v.deep
  · rw [p₀.upper,p₀.lit]
    exact v.tint.symm ▸ v.short
  · rw [p₀.lower,p₀.cold]
    exact j.tray.tint.symm ▸ j.tray.short

theorem level
    (h₀ : Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t)
    (h₁ : Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k) :
    Slice.Depth n ν (Weave.marked N H b s ν) (t+k) := by
  apply q.paint.depth
  · rw [p₀.upper,p₀.lit]
    rw [← v.tint] at h₀
    exact h₀
  rw [p₀.lower,p₀.cold]
  rw [← j.tray.tint] at h₁
  exact h₁


include mask₀

theorem reachable
    (wide : 2 ≤ n) (room : 10*n ≤ N)
    (cov : Covers Γ d) (cov₁ : Covers Γ f.shape)
    (zone : ∀ g, (Γ g).zone = B.area g)
    (p : d.Changed f.owner φ Y) (y : ∀ i, i ∈ Y ↔ i ∈ Δ)
    (w₀ : Displayed n x z₁ s d π y₀) (a₀ : z₁.old = ν)
    (h₀ : Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t)
    (h₁ : Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k)
    (m₁ : t+k ≤ m*m) (l : Tilt.Limit n N H a b m) :
    Tilt.Flex n N H a b m d φ s z₁.old x.notice.script.cuts
      (x.notice.script.addresses y₀) z₁.board.2.1 := by
  have lift := anchored j p₀ q cov cov₁ zone p y
  have dep := level v j p₀ q h₀ h₁
  have ready := amounts v j p₀ q mask₀
  obtain ⟨t₀,r₀⟩ := w₀.same
  refine ⟨w₀.strong,w₀.pair,w₀.cpt,?_,sound p₀ q w₀ a₀,l,lift,?_,?_,
    (light_after v p₀ q).bound,ready.2⟩
  · rw [a₀]
    exact q.padded (a₀.symm.trans r₀)
  · rw [a₀]
    exact Or.inl fun i => (dep i).trans m₁
  rw [a₀]
  exact (budget_nodes v j p₀ q wide).trans room
theorem reachable_or
    (wide : 2 ≤ n) (room : 10*n ≤ N)
    (cov : Covers Γ d) (cov₁ : Covers Γ f.shape)
    (zone : ∀ g, (Γ g).zone = B.area g)
    (p : d.Changed f.owner φ Y) (y : ∀ i, i ∈ Y ↔ i ∈ Δ)
    (w₀ : Displayed n x z₁ s d π y₀) (a₀ : z₁.old = ν)
    (h₀ : m = H ∨ ∃ t k, Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t ∧
      Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k ∧ t+k ≤ m*m)
    (l : Tilt.Limit n N H a b m) :
    Tilt.Flex n N H a b m d φ s z₁.old x.notice.script.cuts
      (x.notice.script.addresses y₀) z₁.board.2.1 := by
  have lift := anchored j p₀ q cov cov₁ zone p y
  have ready := amounts v j p₀ q mask₀
  obtain ⟨t₀,r₀⟩ := w₀.same
  refine ⟨w₀.strong,w₀.pair,w₀.cpt,?_,sound p₀ q w₀ a₀,l,lift,?_,?_,
    (light_after v p₀ q).bound,ready.2⟩
  · rw [a₀]
    exact q.padded (a₀.symm.trans r₀)
  · rw [a₀]
    rcases h₀ with rfl|⟨t,k,h₀,h₁,m₁⟩
    · exact Or.inr ⟨(light_after v p₀ q).bound,ready.2.trans (Nat.sub_le _ _)⟩
    have dep := level v j p₀ q h₀ h₁
    exact Or.inl fun i => (dep i).trans m₁
  rw [a₀]
  exact (budget_nodes v j p₀ q wide).trans room

end Stowed
end NR15.Root.Cargo
