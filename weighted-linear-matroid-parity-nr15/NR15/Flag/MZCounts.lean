import NR15.Flag.MZBound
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
namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem edge (b : k < κ.1) :
    Height.Edge (orderTag n η) k l ↔ Height.Edge (orderTag n κ) k l := by
  constructor
  · rintro ⟨i,a,x,u,v,f⟩
    have z := u.trans_eq w.count
    refine ⟨e i,(w.zone b i).mp a,x,z,(w.zone z i).mp v,?_⟩
    intro t a d g
    exact f _ a d ((w.zone (d.trans z) i).mpr g)
  rintro ⟨i,a,x,u,v,f⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  refine ⟨j,(w.zone b j).mpr a,x,u.trans_eq w.count.symm,(w.zone u j).mpr v,?_⟩
  intro t a d g
  exact f _ a d ((w.zone (d.trans u) j).mp g)

theorem tally (b : k < κ.1) (B : ℕ → Option ℤ) :
    Height.tally (orderTag n η) B k = Height.tally (orderTag n κ) B k := by
  have y : lengthAt (orderTag n η) k = lengthAt (orderTag n κ) k := w.slots.time _ b
  have z : beginAt (orderTag n η) k = beginAt (orderTag n κ) k := w.slots.price _ b
  simp only [Height.tally,Height.linked,w.edge b,y,z]
  congr 2

theorem invoice (h : Tidy.Invoice n κ ν L) :
    Tidy.Invoice n η (ν ∘ e) L := by
  obtain ⟨Z,a,u⟩ := h.amount
  constructor
  refine ⟨Z.map e.symm,fun i b => List.mem_map.mpr ⟨e i,a _ b,e.symm_apply_apply _⟩,?_⟩
  intro B f
  rw [w.count]
  refine (sum_congr rfl (fun i h => w.tally (mem_range.mp h) B)).trans_le (u B ?_)
  intro k b y
  obtain ⟨i,g,m⟩ := f k (b.trans_eq w.count.symm) y
  obtain ⟨j,a,rfl⟩ := List.mem_map.mp g
  have s := (w.zone b _).mp m
  rw [Equiv.apply_symm_apply] at s
  exact ⟨j,a,s⟩

end Trace

theorem mass_equal {u : Cut.Size} (p : ∀ i, i ∈ R ↔ e i ∈ Z) :
    mass u (χ ∘ e) R = mass u χ Z := by
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  simp only [p i,Function.comp_apply]

theorem big_equal {u : Cut.Size} (p : ∀ i, i ∈ R ↔ e i ∈ Z) :
    big u (χ ∘ e) R ↔ big u χ Z := by
  unfold big
  rw [mass_equal p]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,v,t⟩
    exact ⟨e i,(p i).mp v,t⟩
  rintro ⟨i,v,t⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨j,(p j).mpr v,t⟩

namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem rows (u : k < κ.1) : (Bands.rows (χ ∘ e) (Old.area n η k)).card =
    (Bands.rows χ (Old.area n κ k)).card := by
  apply Nat.cast_injective (R:=ℤ)
  rw [← Needles.rows_eq,← Needles.rows_eq]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  simp only [w.zone u i,Function.comp_apply]

theorem nearby (g : Needles.Nearby χ κ D) : Needles.Nearby (χ ∘ e) η D := by
  intro i a
  refine le_trans (card_le_card ?_) (g (e i) a)
  intro t h
  obtain ⟨b,x,y⟩ := mem_filter.mp h
  have l : Runs.tip D t < κ.1 := w.origin.blocks.room (mem_range.mp b)
  rw [w.rows l] at x
  exact mem_filter.mpr ⟨b,x,(w.zone l i).mp y⟩

theorem marked (u : k < κ.1) :
    Weave.marked N H b (χ ∘ e) η k ↔ Weave.marked N H b χ κ k := by
  unfold Weave.marked
  rw [Weave.sizeAt_eq (a:=b),Weave.sizeAt_eq (a:=b),mass_equal (w.zone u),w.pin u]
  simp [Branched.signs]

theorem depth (g : Slice.Depth n κ (Weave.marked N H b χ κ) t) :
    Slice.Depth n η (Weave.marked N H b (χ ∘ e) η) t := by
  intro i
  rw [w.count]
  refine le_trans (card_le_card ?_) (g (e i))
  intro k h
  obtain ⟨u,x,y⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨u,(w.marked (mem_range.mp u)).mp x,(w.zone (mem_range.mp u) _).mp y⟩

theorem flagged (u : k < κ.1) : Reel.flagged η (ν ∘ e) k ↔ Reel.flagged κ ν k := by
  constructor
  · rintro ⟨i,x,z⟩
    exact ⟨_,(w.zone u i).mp x,z⟩
  rintro ⟨i,x,z⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨_,(w.zone u j).mpr x,z⟩

variable {lit' : Mem Bool}
theorem heavy (u : k < κ.1) (y : Bands.colors n lit' = Bands.colors n lit ∘ e)
    (v : Cut.Size) :
    Slice.heavy n η lit' v k ↔ Slice.heavy n κ lit v k := by
  change big v (Bands.colors n lit') _ ↔ big v (Bands.colors n lit) _
  rw [y]
  exact big_equal (w.zone u)

theorem loose (y : Bands.colors n lit' = Bands.colors n lit ∘ e)
    (h : Matching.Loose χ κ lit N H lo) :
    Matching.Loose (χ ∘ e) η lit' N H lo := by
  intro k g l f t s j
  have k₁ := g.trans_eq w.count
  have l₁ := f.trans_eq w.count
  rw [w.pin k₁,w.pin l₁,Function.comp_apply,Function.comp_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply] at j
  apply (w.heavy k₁ y _).mpr
  refine h k k₁ l l₁ t ?_ j
  ext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [←w.zone k₁,←w.zone l₁,s]
end Trace

end NR15.Flag.Macro.Migrate
