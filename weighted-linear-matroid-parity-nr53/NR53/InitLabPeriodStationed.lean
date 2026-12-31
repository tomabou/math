import NR53.InitLabPeriodArranged
import NR53.InitLabPeriodStopsMove
import NR53.InitLabPeriodPositioned

/-! Preserve the terminal pages over a numerical move under the visible link invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}

theorem Fenced.map_tier {ν : Fin n → ℕ} (e : Fenced μ σ u L j)
    (f : ∀ k M, M ⊆ L → k ∈ M → σ k M → τ k M)
    (q : Tier ν γ u L j) : Fenced μ τ u L j := by
  induction e with
  | stop b t => exact .stop b (f _ _ Set.Subset.rfl q.here t)
  | more b h ih =>
    refine .more b ?_
    intro i v
    exact ih i v (fun k M s => f k M (fun {_} l => (s l).1))
      (q.down v (fun i t => Nat.zero_le _ |>.trans_lt (b i t)))

theorem Sheltered.retier (e : Sheltered μ σ x) (b : Arranged n c x)
    (f : ∀ k M, k ∈ M → σ k M → τ k M) : Sheltered μ τ x :=
  fun i => (e i).map_tier (fun k M _ => f k M) (b i)

theorem Partitioned.walk_arranged (e : Partitioned c α γ s H x)
    (v : Locked d t (c.levels n) ρ x)
    (b : Arranged n c x) (pos : 0 < d)
    (w : Front.Walk R x pieces y) (u : t + leftTime x < d+2) :
    Partitioned c α γ s H y := by
  have copied := (v.walk pos w u).2
  exact (Sheltered.walk e v pos w u).retier (b.walk w) fun j L _ z =>
    z.copy (fun i _ => copied i) (fun i _ => v.price pos w u i)

set_option maxHeartbeats 500000 in
theorem Partitioned.move_arranged [Fintype G] {z₀ : Depot F} {l : ℕ}
    (e : Partitioned c α γ s H (start z₀ 0))
    (v : Locked d t (c.levels n) ρ (start z₀ 0))
    (b : Arranged n c (start z₀ 0))
    (pos : 0 < d) (w : Stacked R (start z₀ 0) pieces) (u : t + 2*l < d+2) :
    ((run z₀ l).1.1.1.1.1.1 = n) →
    (∀ i : Fin n, (run z₀ l).1.1.1.1.2.2.2 i.val ≠ 0 → ((run z₀ l).2 i.val).1 = 0) →
    Partitioned c α γ s H (start (moved z₀ l) 0) := by
  intro size flat
  have h : Stacked R (start z₀ l) pieces :=
    ⟨⟨w.root.data,w.root.pair,w.root.base,w.root.same⟩,w.clean,w.saved⟩
  have v₀ : Locked d t (c.levels n) ρ (start z₀ l) := v.copy rfl rfl
  have e₀ : Partitioned c α γ s H (start z₀ l) := e
  have b₀ : Arranged n c (start z₀ l) := b
  have y := e₀.walk_arranged v₀ b₀ pos (Front.walk h) u
  have ord := b₀.walk (Front.walk h)
  have lock := (v.move pos w u).1
  apply Sheltered.retier y ord
  intro j L _ a
  refine a.copy (fun _ _ _ _ => rfl) ?_
  intro i _ m
  have r : (run z₀ l).1.1.1.1.2.2.2 i.val = 0 :=
    Classical.byContradiction fun t => m.ne' (Nat.eq_zero_of_le_zero
      ((lock.time i).held.trans_eq ((lock.depth i).head.mp (flat _ t))))
  have k : zeroTips (run z₀ l) i.val = (run z₀ l).1.1.1.2 i.val := by
    rw [zeroTips,size,tab_in _ _ i.isLt,ite_eq_left r]
  change originalPrice _ _ (zeroTips (run z₀ l) i.val) _ = _
  rw [k]
  rfl

/-! State shared by initial and regenerated directories, with a persistent allowance for row changes. -/
def Clearance (c : Stock F) (γ : Fin n → Bool) (H : ℕ) (x : Cabinet F) :=
  Sheltered (c.levels n) (fun j L => c.virtual j.val ≠ true → ¬ TwoAxes L →
    ((Bands.rows γ L).erase j).card + 2 ≤ H) x

structure Stationed (c : Stock F) (b : Addr) (α : Fin n → Fin m → Prop)
    (D d H t N : ℕ) (ρ : Fin n → ℕ) (old x : Cabinet F) : Prop where
  labels : c.LabelsAt (Stock.columns n x) m d
  partition : Partitioned c α (Stock.columns n x) (Front.paint n x.1.1) H x
  clock : Locked D t (c.levels n) ρ x
  order : Arranged n c x
  sums : ∀ i : Fin n, Pile.Sums i.val (piles n x i)
  ids : c.indexOf = Mark.reverseIndex b m
  prior : Prior n N c old x
  clearance : Clearance c (Stock.columns n x) H x

theorem Stationed.grant (v : Stationed c b α D d H t N ρ old x)
    (w : Stock.Traceable R S x c
      (Mark.color ℓ root {i | c.virtual i.val = true} (leafPrice n (c.strip x)))
      b u₀ root y₀)
    (loc : Names ℓ b)
    (e : Mark.Exposed ℓ root (Stock.scope R S) c)
    (a : ∀ i ∈ Stock.scope R S, ∀ k, α i k → i ∈ Mark.legs ℓ k)
    (u : t < D+2) (f : 5*D+2 ≤ d)
    (max : m+n ≤ N) (room : 12*(n+1) ≤ N) :
    c.Present x R (Stock.columns n x) d m N ∧ d+1 ≤ c.bound ∧
      c.ReadyOn x (Mark.color ℓ root {i | c.virtual i.val = true}
        (leafPrice n (c.strip x))) (Stock.columns n x) R S H d :=
  by
    obtain ⟨pieces,h⟩ := w.branches
    obtain ⟨shape,span₀,f₀⟩ := w.casting
    have l := v.labels
    have k : c.Present x R (Stock.columns n x) d m N :=
      ⟨l.size,l.tags,Nat.le_of_succ_le l.depth,l.room,max,room,l.side,v.clock.depth,
        ((arranged_iff h.root.data).mp v.order).exactSize⟩
    exact ⟨k,l.depth,Stock.prepared k h v.clock u f v.partition
      (e.marked l.size f₀.marks loc v.ids a x) w.pins⟩

end NR53.Branched.Rescan.Period
