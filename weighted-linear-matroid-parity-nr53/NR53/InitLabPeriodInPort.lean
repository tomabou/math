import NR53.InitLabPeriodDormant
import NR53.InitLabPeriodSurround
import NR53.InitLabPeriodSurroundPrice
import NR53.InitLabPeriodStationStep
import NR53.RestartDepot

/-! Update the label relation on the entire forest without visiting any inactive branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
namespace Bound

theorem new_pairs (a₀ : α.Pairs (localName root))
    (same : ∀ i ∈ α.zone, ν i = root i)
    (fibre : ∀ i ∈ α.zone, ∀ k, ν k = root i ↔ root k = root i) :
    α.Pairs (localName ν) := by
  induction α with
  | void => trivial
  | pair j i =>
    refine ⟨(same j (.inl rfl)).trans a₀.1,(same i (.inr rfl)).trans a₀.2.1,?_⟩
    intro k y
    exact a₀.2.2 k (((fibre j (.inl rfl) k).mp (y.trans a₀.1.symm)).trans a₀.1)
  | merge _ _ w u =>
    exact ⟨w a₀.1 (fun _ m => same _ (.inl m)) (fun _ m => fibre _ (.inl m)),
      u a₀.2 (fun _ m => same _ (.inr m)) (fun _ m => fibre _ (.inr m))⟩
  | stretchBy _ _ w => exact w a₀ same fibre

theorem new_labels (a₀ : Refill.Labels root root X)
    (same : ∀ i ∈ X.zone, ν i = root i)
    (fibre : ∀ i ∈ X.zone, ∀ k, ν k = root i ↔ root k = root i) :
    Refill.Labels ν ν X := by
  induction X with
  | real _ => exact new_pairs a₀ same fibre
  | cut _ α =>
    intro j h
    refine ⟨rfl,fun k => ?_⟩
    rw [same _ h,fibre j h]
    exact (a₀ j h).2 k
  | merge _ _ w u =>
    exact ⟨w a₀.1 (fun _ m => same _ (.inl m)) (fun _ m => fibre _ (.inl m)),
      u a₀.2 (fun _ m => same _ (.inr m)) (fun _ m => fibre _ (.inr m))⟩
  | rise _ _ w => exact w a₀ same fibre

theorem Dormant.labels (a₀ : Dormant τ root X) (l : Refill.Labels root root X) :
    Refill.Labels (completed root τ) (completed root τ) X :=
  new_labels l (fun _ h => a₀.same h) (fun _ h => a₀.same_fibre h)

/-! Changing the dummy labels leaves every compressed active frame unchanged at every time. -/
namespace Dormant

section
variable (a₀ : Dormant τ root X) (q : Face x root X E p P B)
    (size : x.width = n) (count : x.count = X.nodes)
    (key : ∀ i : Fin n, x.root i.val = (root i).val)
    (mem : ∀ i, real i.val = (Recording.label τ i).val)

include a₀ q

theorem face (real : Mem ℕ) :
    Face (refreshed n x real) (completed root τ) X E p P B := by
  refine ⟨.adjust q.tape (Refill.odd n x.rows)
    (fun i h => ⟨rfl,rfl,rfl,(a₀.same h).symm⟩),q.leaves,q.fits⟩

include count key mem

omit q count in
theorem seen (u : i ∈ X.zone) (k : ℕ) :
    (refreshed n x real).cell i.val k = x.cell i.val k := by
  refine cell_eq (i:=i) ?_ _
  exact (refresh_root mem key i).trans ((congrArg Fin.val (a₀.same u)).trans (key i).symm)

theorem pile (i : Fin n) (k : ℕ) (h : k ≤ x.count) :
    (refreshed n x real).pile n k i = x.pile n k i := by
  by_cases y : i ∈ X.zone
  · exact congrArg (fun v => v.2.2) (a₀.seen key mem y k)

  have r : (tag x n).Fresh k {i} := by
    rintro l v j (rfl : j = i) t
    exact y (q.tape.kept.taped.span.inside _ (Nat.zero_le _)
      (by rw [zero_add,← count]; exact v.trans_le h) _ t)
  have r' : (tag (refreshed n x real) n).Fresh k {i} := r
  rw [File.pile,File.pile,before r' (Set.mem_singleton i),before r (Set.mem_singleton i)]
  rfl

theorem towers (size : x.width = n) :
    (refreshed n x real).towers = x.towers := by
  funext i
  by_cases h : i < x.width
  · have t := a₀.pile q count key mem ⟨i,h.trans_eq size⟩ _ le_rfl
    simpa only [File.towers,File.line,show (refreshed n x real).width = x.width from rfl,
      tab_in _ _ h,show (refreshed n x real).count = x.count from rfl,File.pile] using t
  simp only [File.towers,show (refreshed n x real).width = x.width from rfl,tab_out _ _ (not_lt.mp h)]

end

/-! Transfer the bottom cells and the uncompressed semantic tree along completion of the dormant labels. -/
section
variable (a₀ : Dormant τ root X) (q : Face x root X E p P B)
    (count : x.count = X.nodes)
    (key : ∀ i : Fin n, x.root i.val = (root i).val)
    (mem : ∀ i, real i.val = (Recording.label τ i).val)

include a₀

theorem tree {v₁ : Fin n → Fin n → F} (g : Phys.Tree E root u j L v₁) (inside : L ⊆ X.zone) :
    Phys.Tree E (completed root τ) u j L v₁ := by
  induction g with
  | leaf h pair base blank e =>
    refine .leaf h ?_ base blank e
    intro i
    rw [pair,a₀.same (inside h),a₀.same_fibre (inside h)]
  | node h child sub pt _ cross entry ih =>
    exact .node h child sub pt (fun _ m => ih _ m (Set.Subset.trans (sub _ m) inside)) cross entry

include q count key mem

theorem tops (g : Tops x E root (origins x n) p x.count X.full B P f G) :
    Tops (refreshed n x real) E (completed root τ) (origins x n) p x.count X.full B P f G := by
  refine ⟨g.split,g.central,g.raw,?_⟩
  intro j h
  have sub : Reader.part f j ⊆ X.zone := g.split.closed h
  have eq : (refreshed n x real).pile n x.count = x.pile n x.count :=
    funext (fun i => a₀.pile q count key mem _ _ le_rfl)
  have r := g.part _ h
  refine ⟨?_,by rw [eq];exact r.past,r.tint,by rw [eq];exact r.shelf,
    by rw [eq];exact a₀.tree r.tree sub,by rw [eq];exact r.thin⟩
  intro i m
  refine ⟨?_,?_⟩
  · rw [a₀.seen key mem (sub m)];exact (r.live i m).head
  exact (price_eq x _ i _).trans (r.live i m).price

theorem distance (h : Distance n D t x mask len) :
    Distance n D t (refreshed n x real) mask len := by
  have eq : (refreshed n x real).pile n (refreshed n x real).count = x.pile n x.count :=
    funext (fun i => a₀.pile q count key mem _ _ le_rfl)
  constructor
  · rw [eq];exact h.upper
  rw [eq];exact h.lower

theorem spare (sp : Spare n D t H x mask) : Spare n D t H (refreshed n x real) mask := by
  intro k time j K h pin area vis two high
  have r : k < x.count := time
  have y := q.tape.kept.taped.span.inside k (Nat.zero_le _)
    (by rw [zero_add,← count];exact r) j ((area j).mpr h)
  change 4*D+t < through ((refreshed n x real).pile n x.count j)
    ((refreshed n x real).pile n (k+1) j).2.1 at high
  rw [a₀.pile q count key mem j x.count le_rfl,a₀.pile q count key mem j _ r] at high
  refine sp k r j K h ?_ area vis two high
  simpa only [File.pin,a₀.seen key mem y] using pin

end

end Dormant

/-! All fields for a renewed period state follow from this one postorder view. -/
namespace Launchpad
variable (w : Launchpad x τ b real root mask v X) (q : Face x root X E p P B)
    (a₀ : Surround y x X f p)
    (t₀ : Tops x E root (origins x n) p x.count X.full B P f G)

include w q a₀ t₀

set_option maxHeartbeats 1250000 in
theorem resumed (h : Marking x n mask len) (s : Distance n D t x mask len)
    (sp : Spare n D t H x mask) (count : x.count ≤ 120*N) (d : ℕ) :
    let z := deposited n x mask len y
    let c := deck n m d D t x (raw n x real) b v mask
    Stationed c b (ticket τ) D d H t N (fun i => pointed z i.val (c.levels n i))
      (Repair.Actual.localInput x 0 0 0) z := by
  intro z c
  have dep (i) (_ : i ∈ X.zone) := w.regular q t₀ i
  have e := w.ledger q
  have a : Stock.columns n z = Hubs.side (small n x.rows) := a₀.side
  have r : Front.paint n z.1.1 = tones n x.rows := a₀.colour
  refine ⟨?_,?_,w.clock q t₀ h s y,w.arranged q a₀ t₀ h d D t,w.sums,rfl,
    w.prior count len d D t y,?_⟩
  · rw [a]
    exact issued_labels d
  · rw [a,r,Partitioned,show piles n z = shows x n mask len from deposited_piles w.size]
    exact w.shelter q a₀ t₀ s (e.matched sp dep (a₀.fees t₀ w.size) d len)
      (fun _ _ small visible => .pair small visible)
  rw [a]
  exact w.shelter q a₀ t₀ s (e.reserved sp dep h)
    (fun _ _ small _ _ wide => (wide small).elim)

end Launchpad

/-! A projected postorder image and its genuine ranges determine the mixed names, including inactive gates. -/
section

structure InPort (x : Refill.File F) (τ : Reprice.Task (Ordinary.Name m S) n)
    (b : Addr) (root : Fin n → Fin n)
    (mask : Mem Bool) (v : Fast.Ranges) (X : Upper (Fin n)) : Prop where
  size : x.width = n
  rows : x.rows ≤ n
  space : n ≤ 4*(massOf (small n x.rows)+m+1)
  room : m ≤ n
  keys : Names (layout τ) b
  entries : ∀ i : Fin n, b.2.1 i.val = (Recording.label τ i).val
  current : ∀ i : Fin n, x.root i.val = (root i).val
  realm : X.zone = Restart.realm τ
  scope : ∀ i ∉ X.zone, root i = i
  fixed : ∀ i, root (root i) = root i
  paired : ∀ i ∈ X.zone, root i = root (Recording.label τ i)
  visible : ∀ i ∈ X.zone, i ∉ X.hidden → Recording.label τ (root i) = Recording.label τ i
  active : ∀ i ∈ X.zone, ∃ k, ticket τ i k
  priority : Restitch.Priority x n
  marks : ∀ i : Fin n, mask i.val = true ↔ i ∈ X.hidden
  large : ∀ i ∈ X.hidden, ¬TwoAxes {k | root k = root i}
  fresh : Fast.Good x v
  nested : Slim.Nested x
  labels : Refill.Labels root root X
  count : x.count = X.nodes

namespace InPort

variable (w : InPort x τ b root mask v X) (q : Face x root X E p P B)
include w q

theorem dormant : Dormant τ root X :=
  q.dormant w.labels w.realm w.scope w.fixed w.paired

theorem launch :
    Launchpad (refreshed n x b.2.1) τ b b.2.1 (completed root τ) mask v X := by
  have a₀ := w.dormant q
  refine ⟨w.size,w.rows,w.space,w.room,w.keys,w.entries,refresh_root w.entries w.current,
    a₀.agree,?_,w.active,Bound.priority w.priority _,w.marks,?_,
    ⟨w.fresh.partition,w.fresh.inside,w.fresh.live,w.fresh.hit⟩,
    ⟨w.nested.has,w.nested.up⟩,a₀.labels w.labels,w.count⟩
  · intro i h g
    rw [a₀.same h,w.visible _ h g]
  intro i h
  have e := X.hidden_subset h
  rw [a₀.same e,show {k | completed root τ k = root i} = {k | root k = root i} from
    Set.ext (a₀.same_fibre e)]
  exact w.large i h

end InPort

end

end Bound

end NR53.Branched.Rescan.Period
