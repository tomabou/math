import NR15.Root.MdRest
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR15.Root.Pivot

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u : Mem F}


open NR15.Laurel NR15.Root.Weave NR53.Postorder NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid NR53.Branched.UpperFile
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Phys NR53.Wedge.Recover NR53.Branched.Restitch
variable {z : Wave F} [NeZero z.width]
  {r ρ φ : Fin z.width → Fin z.width} {d : Upper (Fin z.width)}
  {π₀ τ : Fin z.width → ℤ} {δ : Fin z.width → Bool}
  {Δ₀ : Set (Fin z.width)} {Z₀ W : List (Fin z.width)} {w b₀ : ℤ}
  {T T₁ : FamilyOut F (Fin z.width)}
  {M C B : Form F (Fin z.width → F)}
  {E E₁ : Ext F (Fin z.width → F) ≃ₗ[F] Ext F (Fin z.width → F)}
  {t₀ y₀ : Ext F (Fin z.width → F)}

open NR15.Root.Slice NR15.Root.Tidy Matrix
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair.Actual.Forest NR53.Contacts.Remap
open NR53.Postorder.Split
variable {N H a R₀ M₀ P₀ Q₀ d₀ : ℕ}
  {D D₁ : Postorder.Split.Table} {p₀ p₁ : Mem ℕ}
  {V V₀ V₁ : Grid F} {r₁ : Fin z.width → Fin z.width}
local notation "J₀" => Z₀++W
local notation "K₀" => Spin.physical (forestForm M E)
local notation "K₁" => Spin.physical (forestForm C E₁)
local notation "χ₀" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Wave.board z)) (Fin.val i)
local notation "χ₁" => fun i : Fin (Wave.width z) => Prod.fst (Prod.snd (Prod.fst (Prod.fst (Prod.fst (Wave.answer z))))) (Fin.val i)
local notation "ν₀" => Wave.old z
local notation "ν₁" => Prod.snd (Prod.fst (Wave.answer z))


open NR15.Root.Needles NR15.Tier.Track Finset
variable {s₀ l₀ e₀ : ℕ} {β : ℤ} {μ : Replace.Packet F}


open NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Front (Pile)
open NR53.Phys.Reader.Collect NR53.Branched.Rescan.Period NR15.Flag.Panel
open NR53.Branched.Restitch NR53.Postorder.Job

open NR15.Flag
variable {b : ℕ} {lit : Mem Bool} {f : Fin n → Fin n}
  {P' : FamilyOut F (Fin n)} {G' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


open NR15.Cedar NR15.Root.Labels NR15.Root.Weave
open NR53.Repair.Actual.Middle.Veil.Release
variable {Y : Set (Fin z.width)}


open NR15.Root.Slice

/-- The shallow and unrestricted postorder passes give exactly the same
packet and index tables. Above a square root of the radius use the unrestricted
pass. The larger syntactic dimensions here are only used for the extensional
equalities, never for evaluating the bill. -/
def magnify (H : ℕ) := 2*H
def wide (N H : ℕ) := (magnify H * magnify H)*N
def tall (H : ℕ) := magnify H * H
local notation "N'" => wide N H
local notation "H'" => tall H

theorem mass_raised (L : Set (Fin n)) :
    mass (sort (N') (H') a) χ L = magnify H * magnify H * mass (sort N H a) χ L := by
  rw [Cut.mass,Cut.mass,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases e : i ∈ L
  · cases h : χ i <;> simp [e,flavor,Slice.sort,tall,wide] <;> ring
  simp [e]

theorem big_raised (e : 0 < H) (L : Set (Fin n)) :
    big (sort (N') (H') a) χ L ↔ big (sort N H a) χ L := by
  have p : 0 < magnify H * magnify H := by unfold magnify;positivity
  unfold big
  rw [mass_raised]
  change ((magnify H * magnify H * N) * a < _ ∧ _) ↔ (N*a < _ ∧ _)
  rw [mul_assoc, Nat.mul_lt_mul_left p]

theorem low_raised (e : 0 < H) (K : Matrix (Fin n) (Fin n) F) :
    lowTable μ lit (N') (H') a K = lowTable μ lit N H a K := by
  have q : heavy n μ lit (sort (N') (H') a) = heavy n μ lit (sort N H a) :=
    funext fun _ => propext (big_raised e _)
  rw [lowTable,lowTable,q]

theorem size_raised (L : Set (Fin n)) (i : Fin n) :
    sizeAt (N') (H') χ L i = (magnify H:ℤ) * magnify H * sizeAt N H χ L i := by
  rw [sizeAt_eq (a:=0),sizeAt_eq (N:=N) (a:=0),mass_raised]
  unfold wide
  push_cast
  ring

theorem cuts_raised (e : 0 < H) (L : Set (Fin n)) (i : Fin n) :
    (↑(wide N H*a):ℤ) < sizeAt (N') (H') χ L i ↔
      (↑(N*a):ℤ) < sizeAt N H χ L i := by
  rw [size_raised]
  have u : (↑(wide N H*a):ℤ) = (magnify H:ℤ)*magnify H*↑(N*a) := by
    unfold wide;push_cast;ring
  rw [u,mul_lt_mul_iff_right₀ (by unfold magnify;positivity)]

theorem anchored_raised (e : 0 < H) :
    Anchored (N') (H') a γ f χ ↔ Anchored N H a γ f χ := by
  unfold Anchored
  simp only [cuts_raised e]

theorem marked_raised (e : 0 < H) :
    Weave.marked (N') (H') b χ μ = Weave.marked N H b χ μ :=
  funext fun _ => propext (cuts_raised e _ _)
structure Limit (n N H a b M : ℕ) : Prop where
  room : 2*(n+H*H) ≤ N
  span : a ≤ b+1
  scale : 4*(b+1-a)+24 ≤ M*M
  hinge : 4*a+14 ≤ H
  side : 2*(4*(b+1)+5) ≤ H
  small : M ≤ H


namespace Limit
variable (e : Limit n N H a b M₀)
include e

theorem active : 0 < M₀ := Nat.pos_of_ne_zero (fun z => by
  have h := e.scale
  rw [z,Nat.mul_zero] at h
  omega)
theorem width : b+1 ≤ H := by have := e.side;omega
theorem big : 2 ≤ H := by have := e.hinge;omega
theorem cols : n + H*H ≤ N := by have := e.room;omega

theorem regular (h : 2*(M₀*M₀) ≤ H) : Pivot.Space n N H a b M₀ :=
  ⟨e.room,e.span,e.scale,e.hinge,by have := e.side;omega⟩

theorem inflated : Pivot.Space n (N') (H') a b M₀ := by
  have b₀ := e.big
  have c : H ≤ H*H := Nat.le_mul_of_pos_left _ (by omega)
  have d := e.side
  have z := Nat.mul_le_mul e.small e.small
  have y : tall H = H*H+H*H := by unfold tall magnify;ring
  refine ⟨?_,e.span,e.scale,e.hinge.trans (by omega),by omega⟩
  have q : n ≤ magnify H * magnify H * n :=
    Nat.le_mul_of_pos_left _ (by unfold magnify;positivity)
  calc
    _ ≤ 2 * (magnify H * magnify H * n + tall H * tall H) := by gcongr
    _ = magnify H * magnify H * (2*(n+H*H)) := by unfold tall;ring
    _ ≤ _ := Nat.mul_le_mul_left _ e.room

end Limit

structure First (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n)) (ρ : Fin n → Fin n)
    (δ : Fin n → Bool) (μ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (lit : Mem Bool) : Prop where
  strong : Strong d
  pair : Partners d.zone
  cpt : Bands.Compact n lit μ
  pad : Padded n μ
  short : Coat.Short δ μ
  sound : Splice.Sound n (μ,D,p₀)
  room : Limit n N H a b M
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

structure Pack (n N H a b M : ℕ) [NeZero n] (d : Upper (Fin n))
    (ρ : Fin n → Fin n) (π₀ : Fin n → ℤ) (δ : Fin n → Bool)
    (μ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) (lit : Mem Bool) : Prop
    extends Stored n d π₀ δ μ D p₀ lit where
  room : Limit n N H a b M
  tint : Bands.colors n lit = δ
  leaves : Weave.Anchored N H a d ρ δ
  tally : Relaxed n μ δ D (Weave.marked N H b δ μ) (M*M)
  count : μ.1 ≤ N
  rows : 100*Fintype.card {i // δ i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // δ i = true}

namespace Pack
variable (w₂ : Pack n N H a b M₀ γ f π χ μ D p₀ lit)
include w₂

theorem primary :
    Relaxed n μ (Bands.colors n lit) D (heavy n μ lit (sort N H (b+1))) (M₀*M₀) :=
  unmarked_relaxed (by rw [w₂.tint];exact w₂.tally)

theorem permit : Shell.Permit n N H a (b+1) M₀ μ D p₀ lit := by
  have h := w₂.room
  refine ⟨⟨?_,h.room,?_,w₂.count,h.big,h.active,h.small,h.width,w₂.primary⟩,?_,h.span,h.scale⟩
  · change Raw n (Bands.colors n lit) μ D p₀
    rw [w₂.tint]
    exact w₂.bound.toRaw
  · rw [Pivot.rows,w₂.tint]
    have := w₂.run
    omega
  rw [w₂.tint]
  exact w₂.window

theorem maid (k : Upper.Kept (orderTag n μ).Known true 0 γ f π p (signs χ) P' G')
    (l : μ.1 = γ.nodes) (g : γ.Lasting f (signs χ)) :
    Maid n N H a M₀ μ D p₀ lit := by
  have v := w₂.permit.toLayout
  refine ⟨{ v with bottom := le_rfl, depth := v.depth.mono (fun k _ => v.both k) },
    ?_,w₂.room.hinge,?_⟩
  · rw [w₂.tint]
    exact w₂.close
  rw [w₂.tint]
  exact ⟨γ,f,π,p,P',G',k,l,w₂.strong.ripe,w₂.leaves.deep g k⟩


end Pack

structure StoredRoll (n N H a b M : ℕ) [NeZero n] (z : Shelf F)
    (V : Grid F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) (c : Upper (Fin n))
    (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (s : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  ok : Shelf.Ok z c r ρ π τ s Q A₀ A
  tray : Pack n N H a b M c ρ π s z.old D p₀ z.board.2.1
  lined : Match.Lined (Bands.colors n z.board.2.1)
    (lowTable z.old z.board.2.1 N H a (Spin.physical (forestForm A A₀))) V



namespace Limit
variable (e : Limit n N H a b M₀)
include e

theorem grow : (N ≤ wide N H) ∧ (H*H ≤ tall H*tall H) := by
  have d := e.big
  have h : H ≤ tall H := Nat.le_mul_of_pos_left _ (by unfold magnify;omega)
  exact ⟨Nat.le_mul_of_pos_left _ (by unfold magnify;positivity),Nat.mul_le_mul h h⟩
end Limit

namespace Pack
variable (q : Pack n N H a b M₀ γ f π χ μ D p₀ lit)
include q

theorem regular (h : 2*(M₀*M₀) ≤ H) :
    Tray n N H a b M₀ γ f π χ μ D p₀ lit :=
  ⟨q.toStored,q.room.regular h,q.tint,q.leaves,q.tally,q.count,q.rows,q.run⟩

theorem inflated : Tray n (N') (H') a b M₀ γ f π χ μ D p₀ lit := by
  have h := q.room.grow
  have j := lt_of_lt_of_le (by decide : 0 < 2) q.room.big
  refine ⟨q.toStored,q.room.inflated,q.tint,(anchored_raised j).mpr q.leaves,?_,
    q.count.trans h.1,q.rows.trans h.2,q.run.trans (Nat.sub_le_sub_right h.2 _)⟩
  rw [marked_raised j];exact q.tally

end Pack

namespace First
variable (q : First n N H a b M₀ γ f χ μ D p₀ lit)
include q

theorem regular (h : 2*(M₀*M₀) ≤ H) :
    Starter n N H a b M₀ γ f χ μ D p₀ lit :=
  ⟨q.strong,q.pair,q.cpt,q.pad,q.short,q.sound,q.room.regular h,
    q.leaves,q.tally,q.count,q.rows,q.run⟩

theorem inflated : Starter n (N') (H') a b M₀ γ f χ μ D p₀ lit := by
  have h := q.room.grow
  have j := lt_of_lt_of_le (by decide : 0 < 2) q.room.big
  refine ⟨q.strong,q.pair,q.cpt,q.pad,q.short,q.sound,q.room.inflated,
    (anchored_raised j).mpr q.leaves,?_,q.count.trans h.1,q.rows.trans h.2,
    q.run.trans (Nat.sub_le_sub_right h.2 _)⟩
  rw [marked_raised j];exact q.tally

end First

theorem lower {ν : Replace.Packet F}
    (limit : Limit n N H a b M₀)
    (v : Tray n (N') (H') a b M₀ γ f π χ ν D p₀ lit)
    (l : ν.1 ≤ N) (u : 100*Fintype.card {i // χ i = true}+10 ≤ H*H)
    (w : D.1 + 1 ≤ H*H - Fintype.card {i // χ i = true}) :
    Pack n N H a b M₀ γ f π χ ν D p₀ lit := by
  have j := lt_of_lt_of_le (by decide : 0 < 2) limit.big
  refine ⟨v.toStored,limit,v.tint,(anchored_raised j).mp v.leaves,?_,l,u,w⟩
  have t := v.tally
  rw [marked_raised j] at t
  exact t

end NR15.Root.Tilt
