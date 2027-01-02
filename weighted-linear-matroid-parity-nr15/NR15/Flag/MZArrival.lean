import NR15.Flag.MZShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

open NR15.Cedar NR53.Branched.Restitch

theorem Trace.low_invoice {lit' : Mem Bool}
    (w : Trace n χ κ η e D p₀ p₁)
    (d : Bands.colors n lit' = Bands.colors n lit ∘ e)
    (h : Tidy.LowInvoice n κ ν L N H lo lit) :
    Tidy.LowInvoice n η (ν ∘ e) L N H lo lit' := by
  obtain ⟨Z,a,u⟩ := h.amount
  constructor
  refine ⟨Z.map e.symm,fun i b => List.mem_map.mpr ⟨e i,a _ b,e.symm_apply_apply _⟩,?_⟩
  intro B f low
  rw [w.count]
  have v (k) (b : k < κ.1) (x : B k ≠ none) : ¬Slice.heavy n κ lit (Slice.sort N H lo) k :=
    mt (w.heavy b d _).mpr (low _ (b.trans_eq w.count.symm) x)
  refine (sum_congr rfl (fun i h => w.tally (mem_range.mp h) B)).trans_le (u B ?_ v)
  intro k b y
  obtain ⟨i,g,m⟩ := f k (b.trans_eq w.count.symm) y
  obtain ⟨j,a,rfl⟩ := List.mem_map.mp g
  have s := (w.zone b _).mp m
  rw [Equiv.apply_symm_apply] at s
  exact ⟨j,a,s⟩

theorem Trace.first_order {lit' : Mem Bool}
    (g : Trace n χ κ η e D p₀ p₁)
    (r : Weave.Rated n κ Z π) (m : Bands.colors n lit' = Bands.colors n lit ∘ e)
    (o : ∀ k ∈ Matching.chosen n N H lo κ lit ν, ∀ i ∈ Old.area n κ k, ∀ j ∈ Old.area n κ k,
      e.symm i < e.symm j ↔ i < j)
    (p : ∀ k ∈ Matching.chosen n N H lo κ lit ν, Pine.Earlier n κ (Old.area n κ k) κ.1) :
    Matching.Rules n N H lo η lit' (π ∘ e) (ν ∘ e) := by
  have point (k : ℕ) (h : k ∈ Matching.chosen n N H lo η lit' (ν ∘ e)) :
      k ∈ Matching.chosen n N H lo κ lit ν := by
    have a := h.1.trans_eq g.count
    exact ⟨a,mt (g.heavy a m _).mpr h.2.1,mt (g.flagged a).mpr h.2.2⟩
  have stable (k : ℕ) (h : k ∈ Matching.chosen n N H lo η lit' (ν ∘ e))
      (i j : Fin n) (a : ¬ e i ∉ Old.area n κ k) (b : ¬ e j ∉ Old.area n κ k) :
      e i < e j ↔ i < j := by
    simpa only [Equiv.symm_apply_apply] using
      (o k (point k h) (e i) (not_not.mp a) (e j) (not_not.mp b)).symm
  constructor
  · intro k h
    refine g.earlier (ν:=fun i => i ∉ Old.area n κ k) (stable k h) h.1 ?_ (p _ (point k h))
    exact fun i x y => y ((g.zone (point k h).1 i).mp x)
  intro k h
  have v := g.rebase (y₀:=replica n (π ∘ e) η) r rfl (fun i _ => dite_eq_left i.isLt)
  refine v.wins (ν:=fun i => e i ∉ Old.area n κ k) h.1 (stable k h) ?_ (g.available h.1)
  exact fun i x y => y ((g.zone (point k h).1 i).mp x)

/-- A successful pivot or thaw may leave the black rows out of order.
All of the following conditions concern the old physical indices. -/
structure Entry (task : Reprice.Task (Ordinary.Name p S₀) n)
    (d N H M lo b t L C b₀ M₀ : ℕ) (ν : Fin n → Prop) (marks : Mem Bool)
    (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ)
    (c : Upper (Fin n)) (f ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (χ : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) (e : Fin n ≃ Fin n) (l w : Mem ℕ) : Prop where
  ok : Shelf.Ok z c f ρ π τ χ Q A₀ A
  seen : Shelf.Seen z V c f ρ π τ χ Q A₀ A
  travel : Tilt.Travel n N H lo b₀ M₀ c ρ π χ z.old D p₀ z.board.2.1
  short : Matching.Loose χ z.old z.board.2.1 N H lo
  grid : NR15.Root.Match.Lined χ
    (Slice.lowTable z.old z.board.2.1 N H lo (topForm A A₀)) U
  access : Glass.Access c u h a task π τ χ A
  margin : Margin c z.old 0
  count : z.old.1 ≤ 10*n
  tally : Slice.Depth n z.old (Weave.marked N H b χ z.old) t ∨ H*H ≤ t
  deep : Deep (big (Slice.sort N H lo) χ) c
  tracked : ∀ i : Fin n, marks i.val = true ↔ ν i
  ticket : Tidy.LowInvoice n z.old ν L N H lo z.board.2.1
  fee : (4*lo+14)*L ≤ H*C
  scale : Scale n d p N H M lo b t
  code : Code e l w
  tint : χ ∘ e = rowBits n d
  stable : ∀ k ∈ Matching.chosen n N H lo z.old z.board.2.1 ν,
    ∀ i ∈ Old.area n z.old k, ∀ j ∈ Old.area n z.old k, e.symm i < e.symm j ↔ i < j
  earlier : ∀ k ∈ Matching.chosen n N H lo z.old z.board.2.1 ν,
    Pine.Earlier n z.old (Old.area n z.old k) z.old.1
  ambient : r ≤ N

open Wedge.Spin.Crop
variable {b₀ M₀ : ℕ} {l₁ w : Mem ℕ}

namespace Entry
variable (v : Entry task d N H M lo b t L C b₀ M₀ ν marks z V U D p₀ u h a
    c f ρ π τ χ Q A₀ A e l₁ w)
include v

theorem cuts : Compact.Size (Retie.lit n d) n + D.1 + 1 ≤ H*H := by
  have eq : Fintype.card {i : Fin n // (χ ∘ e) i = true} = Fintype.card {i // χ i = true} :=
    Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rw [Pivot.rows,Retie.lit_bits,←v.tint,eq]
  have := v.travel.run
  have := v.travel.rows
  omega

set_option maxHeartbeats 3000000 in
theorem arrival (s : S ⊆ S₀) (g : Trace n χ z.old η e D p₀ p₁) :
    ∃ ξ P E, UpperFrame e.toEmbedding c ξ ∧ Tracks e.toEmbedding A₀ E ∧
      Projects e.toEmbedding Q P ∧
      Grant (shift e task) s d N H M lo b t L C (ν ∘ e) (badge n l₁ marks)
        (shelf n d l₁ w z η) (Migrate.grid n d l₁ V) (Migrate.grid n d l₁ U) D p₁ (address n r l₁ w u)
        (sign n l₁ h) (labels n l₁ w a) ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e)
        P E (A.pull (incl F e.toEmbedding)) := by
  obtain ⟨ξ,P,E,fr,tr,pr,ok,seen⟩ := bring v.code v.tint g v.ok v.seen
  have l : Bands.colors n (Retie.lit n d) = Bands.colors n z.board.2.1 ∘ e := by
    rw [Retie.lit_bits,v.travel.tint,v.tint]
  refine ⟨ξ,P,E,fr,tr,pr,?_⟩
  constructor
  · rw [← v.tint]; exact ok
  · rw [← v.tint]; exact seen
  · exact strong fr v.travel.strong
  · exact sites fr v.travel.pair
  · rw [← v.tint]; exact g.loose l v.short
  · rw [← v.tint]; exact g.bound
  · rw [← v.tint]; exact g.nearby v.travel.close
  · rw [zone_eq fr]; exact g.preferred v.travel.rated
  · exact g.first_order v.travel.rated l v.stable v.earlier
  · have z₀ := v.code.physical v.tint v.grid g v.travel.tint
    rw [v.tint] at z₀
    unfold topForm
    rw [tr.physical]
    exact z₀
  · rw [← v.tint]; exact v.code.access fr v.scale.names v.access
  · exact (space fr v.access.space).restrict s
  · exact g.margin fr v.margin
  · exact g.count.trans_le v.count
  · exact v.cuts
  · unfold WideDepth
    rw [← v.tint]
    apply v.tally.imp g.depth
    intro e₀
    have eq : Fintype.card {i : Fin n // (χ ∘ e) i = true} = Fintype.card {i // χ i = true} :=
      Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
    rw [eq]
    exact ⟨e₀,v.travel.rows⟩
  · rw [← v.tint]; exact Migrate.deep fr v.deep
  · intro i
    rw [badge,tab_in _ _ i.isLt,v.code.direct,v.tracked]
    rfl
  · exact g.low_invoice l v.ticket
  · exact v.fee
  · exact v.scale

end Entry
end NR15.Flag.Macro.Migrate

