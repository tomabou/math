import NR15.Flag.VirtualOverlay
import NR15.Root.MdChill
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


def Isolated (n : ℕ) (ν : Replace.Packet F) (m : Mem Bool)
    (k : ℕ) : Prop :=
  ∀ l < ν.1, m l = true → l ≠ k → Disjoint (Old.area n ν l) (Old.area n ν k)

def Separate (n : ℕ) (μ ν : Replace.Packet F) (f : Mem ℕ) (m : Mem Bool) :=
  ∀ k < ν.1, Extra f μ.1 k → m k = true → Isolated n ν m k

section
open Lens
variable [NeZero n] (v : Lens.Ready z r c d I θ π₁ τ Q A)
    (u : Overlay n μ z.tape π π₁ f I)
include v u

theorem held (h : k < z.depth) (x : Extra f μ.1 k) : z.rest r k = true := by
  have e := u.selected _ h x
  apply (v.dark_iff h).mpr
  exact ⟨(⟨k,e⟩ : vertices I),mem_univ _,le_rfl,Nat.le_add_right _ _⟩

theorem chilling (h : k < z.depth) (x : Extra f μ.1 k) (g : i ∈ Old.area n z.tape k) :
    z.cover r i.val = k := by
  have e := u.selected _ h x
  exact (v.hit e i).mpr ((v.name e).mp g)

theorem distinct_cold : Separate n μ z.tape f (z.rest r) := by
  intro k h x _ l a₀ cold e
  refine Set.disjoint_left.mpr ?_
  intro i y p₀
  have m₀ := chilling v u h x p₀
  obtain ⟨g,y₁,y₂,y₃⟩ := (v.dark_iff a₀).mp cold
  obtain ⟨_,t⟩ := v.freeze.canonical.lock v.tape v.odd
  have fr : (orderTag n z.tape).Fresh 0 d.zone := fun _ h => False.elim ((Nat.not_lt_zero _) h)
  have p := (t.memberAt v.odd fr y₁ y₂ i y).mp y₃
  have b : z.cover r i.val = g.val := (v.hit g.property _).mpr p
  have le : l ≤ g.val := y₂
  exact u.firstAt k h x l (by omega) i p₀ y

theorem distinct_hot : ∀ k < z.depth, Extra f μ.1 k → z.kept r k ≠ true := by
  intro k h e
  have m := held v u h e
  change (!z.dark (cover z r) k) ≠ true
  rw [show z.dark (cover z r) k = true from m]
  decide

theorem split_hot : Separate n μ z.tape f (z.kept r) :=
  fun k h x y => False.elim (distinct_hot v u k h x y)

end
open NR15.Root.Carve
variable [NeZero n]
namespace Overlay
variable (u : Overlay n μ ν π π₁ f I)

include u in
theorem area (h : k < μ.1) : Old.area n ν (f k) = Old.area n μ k := by
  ext i
  change (ν.2.1.2 _).2.2.2.2 i.val = true ↔ _
  rw [u.flags k h]
  exact Iff.rfl

include u in
theorem pinned (h : k < μ.1) : Old.pin n ν (f k) = Old.pin n μ k := by
  simp only [Old.pin,u.flags k h]

theorem origin {i : ℕ} (x : ¬ Extra f μ.1 i) : ∃ j < μ.1, f j = i := by
  simpa [Extra,not_forall] using x

theorem pos_lt (x : k < l) (y : l < idx m ν.1) :
    Tidy.pos m ν.1 k < Tidy.pos m ν.1 l := by
  have z : idx m (Tidy.pos m ν.1 k) = k := (listed m (x.trans y)).2.2
  have t : idx m (Tidy.pos m ν.1 l) = l := (listed m y).2.2
  exact lt_of_not_ge fun h => x.not_ge (by rw [← z,← t];exact increasing m h)

theorem intersect (v : Separate n μ ν f m) (x : k < idx m ν.1) (y : l < idx m ν.1)
    (e : k ≠ l) (p₁ : i ∈ Old.area n (clip n ν m) k) (p₂ : i ∈ Old.area n (clip n ν m) l) :
    ∃ j < μ.1, f j = Tidy.pos m ν.1 k := by
  obtain ⟨a,b,r⟩ := listed m x
  obtain ⟨c,d,s⟩ := listed m y
  apply origin
  intro t
  rw [Tidy.zone x] at p₁
  rw [Tidy.zone y] at p₂
  exact Set.disjoint_left.mp (v _ a t b _ c d
    (fun h => e (r.symm.trans ((congrArg (idx m) h.symm).trans s)))) p₂ p₁

include u in
theorem share (v : Separate n μ ν f m) (x : k < l) (y : l < idx m ν.1)
    (p₁ : i ∈ Old.area n (clip n ν m) k) (p₂ : i ∈ Old.area n (clip n ν m) l) :
    ∃ a b, a < b ∧ b < μ.1 ∧ f a = Tidy.pos m ν.1 k ∧ f b = Tidy.pos m ν.1 l := by
  obtain ⟨a,h,q⟩ := intersect v (x.trans y) y x.ne p₁ p₂
  obtain ⟨b,t,w⟩ := intersect v y (x.trans y) x.ne' p₂ p₁
  exact ⟨a,b,u.order.before h t (by rw [q,w];exact pos_lt x y),t,q,w⟩

include u in
theorem short (v : Separate n μ ν f m)
    (x : ∀ k < ν.1, Old.pin n ν k ∈ Old.area n ν k)
    (w : NR15.Coat.Short χ μ) : NR15.Coat.Short χ (clip n ν m) := by
  intro k a l b h q
  change k < idx m ν.1 at a
  change l < idx m ν.1 at b
  by_contra e
  have p₁ : Old.pin n ν (Tidy.pos m ν.1 k) ∈ Old.area n (clip n ν m) k := by
    rw [Tidy.zone a]
    exact x _ (listed m a).1
  have p₂ := h ▸ p₁
  obtain ⟨r,t,h₀⟩ := intersect v a b e p₁ p₂
  obtain ⟨s,w₀,q₀⟩ := intersect v b a (Ne.symm e) p₂ p₁
  rw [Tidy.zone a,Tidy.zone b,← h₀,← q₀,u.area t,u.area w₀] at h
  rw [copied_pin a,copied_pin b,← h₀,← q₀,u.pinned t,u.pinned w₀] at q
  have z := w r t s w₀ h q
  subst s
  exact e ((listed m a).2.2.symm.trans
    ((congrArg (idx m) (h₀.symm.trans q₀)).trans (listed m b).2.2))

include u in
theorem depth (v : Separate n μ ν f m) (p : 0 < M)
    (s : Slice.Depth n μ (Weave.marked N H b χ μ) M) :
    Slice.Depth n (clip n ν m) (Weave.marked N H b χ (clip n ν m)) M := by
  intro i
  let S := (range (clip n ν m).1).filter fun k =>
    Weave.marked N H b χ (clip n ν m) k ∧ i ∈ Old.area n (clip n ν m) k
  let U := (range μ.1).filter fun k =>
    Weave.marked N H b χ μ k ∧ i ∈ Old.area n μ k
  by_cases a : S.card ≤ 1
  · exact a.trans p
  have x₀ : 1 < S.card := by omega
  have support : S ⊆ U.image (fun k => idx m (f k)) := by
    intro k h
    obtain ⟨x,y,z⟩ := mem_filter.mp h
    have x : k < idx m ν.1 := mem_range.mp x
    obtain ⟨l,r,w⟩ := exists_mem_ne x₀ k
    obtain ⟨l₀,_,t⟩ := mem_filter.mp r
    obtain ⟨o,e,v₀⟩ := intersect v x (mem_range.mp l₀) w.symm z t
    rw [Weave.marked,Tidy.zone x,copied_pin x,← v₀,u.area e,u.pinned e] at y
    rw [Tidy.zone x,← v₀,u.area e] at z
    exact mem_image.mpr ⟨o,mem_filter.mpr ⟨mem_range.mpr e,y,z⟩,
      (congrArg (idx m) v₀).trans (listed m x).2.2⟩
  exact (card_le_card support).trans (card_image_le.trans (s i))

end Overlay

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

