import NR15.Flag.GlassPanel
import NR53.BranchedMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}

open NR15.Root
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {X : Desk F} {z₀ : Mid.Shelf F}
    {a : Mem ℕ} {V U₀ : Grid F} {b : Addr} {m₀ : Mem F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR15.Reel NR15.Filtered Matrix
variable [NeZero n] {K : Matrix (Fin n) (Fin n) F}

open NR53.Front NR53.Branched.Rescan
variable {f : Fin n → Fin n} {G : Fin n → FamilyOut F (Fin n)}

structure Open (X : Desk F) (U : Grid F)
    (e : Reprice.Task (Ordinary.Name p S₀) n)
    (c : Upper (Fin n)) (r : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) (K : Matrix (Fin n) (Fin n) F)
    (f : Fin n → Fin n) (G : Fin n → FamilyOut F (Fin n)) : Prop where
  live : Unlit.Expanded e X.file c r τ Q A₀ A f G
  good : X.pack.Good
  marks : Restart.Marks e X.mark
  quiet : UniformGate e X.pack.size
  names : Names (Branched.layout e) X.addr
  stable : ∀ i, r (r i) = r i
  roots : Roots r f (rowBits n X.pack.size) τ (piles n X.start) K (mat A₀)
  exterior : ∀ i j, f i ≠ f j → K i j = Spin.physical A i j
  inverse : Uncut.change K (mat A₀) = topForm A A₀
  read : Match.Lined (rowBits n X.pack.size) K U
  prices : origins X.file n = π

variable {U : Grid F}

theorem fill_good (h : X.pack.Good) (a : Mem ℕ) : (fill X a).pack.Good :=
  ⟨h.partition,h.inside,h.live,h.hit⟩

theorem open_upper
    (m : Mid.Shelf.Ok z₀ c r ρ π τ w Q A₀ A)
    (s₀ : Mid.Shelf.Seen z₀ V c r ρ π τ w Q A₀ A)
    (g : Slice.Raw n w z₀.old D p₀)
    (few : d ≤ n) (color : w = rowBits n d)
    (v : Access c b m₀ a e π τ w A)
    (read : Match.Lined w (Slice.fullTable z₀.old (topForm A A₀)) U) :
    ∃ f G, Open (fill (ingress z₀ V d D p₀ b m₀) a) U e c (completed r e) π τ Q A₀ A
      (Slice.fullTable z₀.old (topForm A A₀)) f G := by
  let X := fill (ingress z₀ V d D p₀ b m₀) a
  have h := known m s₀ g few color v
  obtain ⟨f,G,u⟩ := h.expanded
  have x := inverse (K:=topForm A A₀) m.tape.taped m.length g
  have gr := tone g m.values.alt m.values.graded
  rw [color] at read gr
  exact ⟨f,G,u,fill_good h.good a,h.marks,h.quiet,v.names,h.sleep.stable,
    Deck.roots (X:=X) u (Slice.through_alt m.values.alt _ _ _) gr
      (faithful m.tape.taped m.length g) x,Deck.off (X:=X) u m g rfl,x,read,funext h.paid⟩

namespace Open
variable (v : Open X U e c r π τ Q A₀ A K f G)
include v

theorem stage : Veil.StageAt ⟨r,v.stable,π⟩ (fun _ => (0:Fin n)) X.start U K (mat A₀) := by
  refine ⟨Deck.rect v.live v.roots.alt v.roots.graded v.read,Deck.proper v.live,
    ?_,?_,Deck.anchor v.live,?_⟩
  · obtain ⟨I,H,a,b,B,R,t,h,_⟩ := Deck.listed v.live v.roots
    exact ⟨I,H,a,b,B,R,t,h,fun _ _ _ => rfl⟩
  · exact fun i j _ => Deck.safe v.live v.exterior i j rfl
  rw [Deck.leaves v.live,v.prices]
  exact fun _ _ => rfl

theorem uncut : Uncut (topForm A A₀) r (piles n X.start) f (Spin.physical A) K (mat A₀) :=
  Deck.external v.live v.roots v.exterior v.inverse

theorem stack : Stacked v.live.hubs X.start (outputs f G) := v.live.stacked v.marks v.quiet

theorem sums : Veil.Sums (piles n X.start) := Deck.sums v.live

theorem leaf : leafPrice n X.start = π := (Deck.leaves v.live).trans v.prices

theorem size : (Repair.printed X.start).1 = (n,X.pack.size) :=
  Prod.ext v.live.size rfl

end Open

theorem paced_launch (u : ι → Desk F × Mem ℕ)
    (h : ∀ i, (u i).1.pack.Good) :
    Paced F u (fun i => (fill (u i).1 (u i).2).launch)
      (fun i => (u i).1.total) (fun i => (u i).1.delay) := by
  have v : Budget (fun i => (u i).1.total) := fun i => (u i).1.pack.floor
  have l : ∀ i, ((u i).1.pack.width:ℝ) ≤ (u i).1.total := by
    intro i
    have g := (u i).1.pack.speed
    unfold Fast.timing at g
    refine le_trans ?_ g
    let x := (u i).1.pack
    change (x.width:ℝ) ≤ (x.tape.1:ℝ)+((x.2.1.1:ℝ)+1)*((x.width:ℝ)+1)
    nlinarith [Nat.cast_nonneg (α:=ℝ) x.tape.1,Nat.cast_nonneg (α:=ℝ) x.width,
      Nat.cast_nonneg (α:=ℝ) x.2.1.1]
  exact ((fill_paid u l v).paced (fun i => (u i).1.delay)).seq
    (launch_paced (fun i => fill (u i).1 (u i).2) (fun i => fill_good (h i) _))

theorem paced_start (u : ι → Desk F × Mem ℕ)
    (h : ∀ i, (u i).1.pack.Good) :
    Paced F u (fun i => (fill (u i).1 (u i).2).start)
      (fun i => (u i).1.total) (fun i => (u i).1.delay) := by
  have v : Budget (fun i => (u i).1.total) := fun i => (u i).1.pack.floor
  exact (paced_launch u h).thenFixed
    (show Fixed F (fun y : Depot F => Branched.start y 0) by circuit) v

end NR15.Flag.Glass
