import NR15.Flag.GlassMount
import NR15.Flag.LeafLayered
import NR15.Tier.WqOrder
import NR53.InitLabPeriodInPort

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


open NR53.Packing NR53.Skew.Hubs

theorem same_label {j i : Fin n} (h : mates (Branched.layout e) j i) :
    Recording.label e j = Recording.label e i := by
  obtain ⟨k,b,rfl,rfl⟩ := h
  cases b <;> simp [Branched.layout,Recording.label,Reprice.Task.name]

theorem real_label {i : Fin n} (h : α.Pairs (localName r))
    (g : α.Pairs (mates (Branched.layout e))) (m : i ∈ α.zone) :
    Recording.label e (r i) = Recording.label e i := by
  induction α with
  | void => exact m.elim
  | pair j k =>
    rcases (show i = j ∨ i = k from m) with rfl|rfl
    · exact congrArg _ h.1
    rw [h.2.1]
    exact same_label g
  | merge _ _ a b =>
    rcases m with m|m
    · exact a h.1 g.1 m
    exact b h.2 g.2 m
  | stretchBy _ _ a => exact a h g m

theorem visible_label (h : Labels r ρ c) (g : c.full.Pairs (mates (Branched.layout e))) :
    ∀ i ∈ c.zone, i ∉ c.hidden → Recording.label e (r i) = Recording.label e i := by
  induction c with
  | real => exact fun _ m _ => real_label h g m
  | cut => exact fun _ m a => (a m).elim
  | merge _ _ a b =>
    rintro i (m|m) v
    · exact a h.1 g.1 _ m (fun w => v (.inl w))
    exact b h.2 g.2 _ m (fun w => v (.inr w))
  | rise _ _ a => exact a h g

variable {U : Grid F}

namespace Open
variable (v : Open X U e c r π τ Q A₀ A K f G)
include v

theorem spread (q : ∀ i, r i = r (Recording.label e i))
    (u : ∀ i : Fin n, a i.val = (Recording.label e i).val)
    (h : Restitch.Priority X.file n)
    (space : n ≤ 4*(massOf (Front.small n X.file.rows)+p+1)) (room : p ≤ n) :
    Spread X.file (raw n X.file a) e X.addr r :=
  ⟨v.names,raw_at v.live.label u,v.live.label,q,h,
    setup_pairs v.live.size v.live.small space room v.names (raw_at v.live.label u) h⟩

theorem status (z : Spread X.file a e X.addr r)
    (l : Labels r r c) (g : c.full.Pairs (mates (Branched.layout e))) :
    StatusAt X.file X.file.count c.full := by
  rw [v.live.count,← Nat.zero_add c.nodes]
  refine z.status v.live.face.tape l v.live.face.leaves (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i h; omega) v.live.face.fits ?_ (visible_label l g)
  rw [v.live.area]
  exact fun i b => (on_leg _).mp b

theorem layered (w : StatusAt X.file X.file.count c.full) : Layered n X.start := by
  intro i
  have pin : currentPin n X.start = f := (Phys.printed (z:=X.start) v.stack.root.data).1
  have piles_eq : piles n X.start = X.file.pile n X.file.count := funext v.live.tower
  rw [pin,piles_eq,Restitch.paint_eq]
  by_cases a : i ∈ realm e
  · have u : i ∈ c.zone := v.live.area.symm ▸ a
    have j := (w i u).tier
    have same : {k | c.full.together k i} = {k | f k = f i} := by
      ext k
      constructor
      · exact v.live.group k i
      intro b
      have y : f k = f i := b
      exact v.live.together _ ((v.live.here k).mpr (y.symm ▸ (v.live.here i).mp a)) _ a y
    rw [(v.live.live i).pin,same] at j
    exact j
  obtain ⟨j,d⟩ := v.live.gate_outside a
  refine .flat (v.live.fixed i) (fun _ => ⟨Units e j,gate e j,?_⟩) ?_
  · intro k t
    exact (v.live.gate_eq j k).mp ((show f k = f i from t).trans d)
  intro k t
  have off : k ∉ realm e := fun b => a ((v.live.here i).mpr
    ((show f k = f i from t) ▸ (v.live.here k).mp b))
  rw [v.live.external_pile off]
  rfl

end Open

theorem Known.seed (v : Known X a e c r π τ w Q A₀ A)
    (m : Open (fill X a) U e c (completed r e) π τ Q A₀ A K f G)
    (g : c.full.Pairs (mates (Branched.layout e)))
    (q : Vote.Rated (fill X a).file n)
    (space : n ≤ 4*(massOf (Front.small n X.file.rows)+p+1)) (room : p ≤ n) :
    StatusAt (fill X a).file (fill X a).file.count c.full :=
  m.status (m.spread v.sleep.agree v.keys q.fair.priority space room) (v.sleep.labels v.labels) g

end NR15.Flag.Glass

