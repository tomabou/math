import NR53.LapwingModelData
import NR53.LapwingColumnsRow
import NR53.LapwingStageFloor
import NR53.InitLabPeriodRecount
import NR53.LapwingRequestSeed
import NR53.LapwingStageGates
import NR53.LapwingWatchModel

/-! The identity change of coordinates recovers the unnormalized table test before the first search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}
open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}
open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}
open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}
open Ordinary Recovery.Extract Substitute.Pool Rack
variable [Fintype U] {D₁ : Family F (Fin n) U} {R₁ : Hubs D₁ G} {T₁ : Set G}
  {δ : ℝ} {p₁ : Recovery.Book.Solver F}
  {H N r t₀ : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₁ : G → Tagged F (Fin n) (Fin (m+n))}
  {board : Tableau F} {l : Answer} {opt : ℕ × ℕ × Bool}
  {g₁ : Fin n → Prop} {q₁ : Fin n → Fin n} {ι : ↥(chosen d l.2) → Fin n}
  {z₀ : Depot F} {τ₁ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
open NR53.Interval
variable {k₀ : ℕ} {e₀ : ↥(chosen d l.2) → Fin n} {v : Recovery.Extract.Readout F}
  {task : NR53.Interval.Request F} {machine : Stock.Engine F k₀ δ} {panel : Tableau F}
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {n₀ κ₀ : ℕ} {book : Ledger.Log F}
    {o : Ledger.Atlas F V₀ n₀ d m}
    {ι₀ : Fin n ↪ Fin n₀} {U₁ : V₀ → Act F n₀}
    {J₁ : Selection m} {Δ : Set (Fin n)} {head : Mem ℕ}
variable {img : Matrix (Fin n) (Fin n) F}

theorem LowerFiles.table_rep
    (y : LowerFiles τ B₀ P₀ x₀ C₀ depth)
    (r : Ledger.Recipe B₀ x₀ C₀ (Recording.label τ) s₀ r₀ m D₀ H₀ stack depth
      (Branched.ticket τ) R₀ ν P₀)
    (inv : Projection.Inverse x₀ C₀ (Recording.label τ) r₀ D₀ H₀ f)
    (base : BaseForm K₀ J₀ S₀ (Branched.layout τ) C₀)
    (alt : Alt (Projection.exposed C₀ (Recording.label τ) (tables n r₀ D₀ H₀ x₀) f)) :
    TableRep y.atlas K₀ J₀ τ (Function.Embedding.refl _) (starter F B₀)
      (Projection.exposed C₀ (Recording.label τ) (tables n r₀ D₀ H₀ x₀) f) := by
  let M := matrixForm alt
  have e : Spin.physical M =
      Projection.exposed C₀ (Recording.label τ) (tables n r₀ D₀ H₀ x₀) f :=
    Branched.physical_eq alt
  have q : B₀.avoids (1 : Matrix (Fin n) (Fin n) F) :=
    fun _ _ _ _ => ⟨rfl,rfl⟩
  obtain ⟨one,eq⟩ := y.info.original_table (M:=M) r.anchors r.verified r.rows
    (Projection.label_fixed τ) inv y.orig.confined y.atlas.nodup y.atlas.all q
    (by rw [e,Repair.transport_one])
  rw [Repair.transport_one] at eq
  refine ⟨M,e,?_⟩
  intro E tr
  rw [← same_tracks tr]
  have b : BaseForm K₀ J₀ S₀ (Branched.layout τ)
      (Spin.physical (forestForm M (chain B₀ y.lower (starter F B₀) y.atlas.order))) :=
    by rwa [eq]
  have w : (scalarRow M).comp (chain B₀ y.lower (starter F B₀) y.atlas.order).toLinearMap =
      scalarRow (forestForm M (chain B₀ y.lower (starter F B₀) y.atlas.order)) :=
    LinearMap.ext fun x => forestForm_vac M (initial_operator y.orig.spin _ _) one x
  have k := b.represents
  rw [← w] at k
  exact k

/-! Equality of the trimmed clock with the chosen original pile level, giving the per-axis invariant for all virtual components. -/
theorem Projection.clock_at {u₀ : ℕ}
    (q : Verified x₀ C₀ root s₀) (z : r₀ ≤ n)
    (c₀ : Virtual r₀ H₀ x₀ D₀ u₀ i) :
    let a := tables n r₀ D₀ H₀ x₀
    currentLengths n (trimmed n a x₀) i.val = lengthAt (x₀.2 i.val) u₀ := by
  intro a
  have e := (in_virtual q z).mpr ⟨i,u₀,c₀,c₀.1.held⟩
  have t := q.member_data c₀.1 c₀.1.held r₀ H₀
  unfold currentLengths
  rw [tab_in _ _ i.isLt,trimmed_at,rebuilt,ite_eq_left e,t.1,reroot_height,Nat.add_sub_cancel]
  have k := reroot_path i.val (a.owners i.val) (x₀.2 i.val) (d:=u₀) le_rfl
  rw [path_next,path_next,reroot_path _ _ _ (Nat.le_succ _)] at k
  exact Nat.add_left_cancel k

theorem Projection.clock_start
    (r : Ledger.Recipe B₀ x₀ C₀ (Recording.label τ₁) s₀ r₀ m D₀ H₀ stack depth
      (Branched.ticket τ₁) R₀ ν P₀)
    (size : signs (Stock.columns n (trimmed n (tables n r₀ D₀ H₀ x₀) x₀)) = s₀) :
    let y := trimmed n (tables n r₀ D₀ H₀ x₀) x₀
    Bound.Live (a₁:=l) τ₁ y c b root board opt rank H N t₀ D₀ 0 ρ₀ x₀ R₁ g₁ q₁ e₀ →
    PlacedCells B₀ x₀ depth (Mark.mixed m b u₀ root shape span₀) c (leafPrice n (c.strip y)) →
    AtClock (Function.Embedding.refl _) B₀ (starter F B₀) c.virtual root
      (leafPrice n (c.strip y)) (signs (Stock.columns n y)) (currentLengths n y) := by
  intro y act v
  refine ⟨starter_valid F B₀,fun _ i _ => ⟨i,rfl⟩,v.flag,v.key,?_,?_⟩
  · intro g i h
    obtain ⟨d,_,_,_,_,_,fee,pair,_⟩ := r.load g
    have fixed (i) (m : i ∈ B₀.area g) : root i = B₀.axis g := v.key _ _ m
    have time := act.common_length ((fixed i h).trans (fixed _ (B₀.mem g)).symm)
    change leafPrice n (c.strip y) i =
      stretch (edge (B₀.axis g) (B₀.axis g) (B₀.price g)) (B₀.axis g)
        (currentLengths n y i.val) i
    rw [edge_self,time,v.old g i h,pair i h,fee,clock_at r.verified r.rows (r.anchors.cuts g)]
  intro g i _
  change signs (Stock.columns n y) i = edge (B₀.axis g) (B₀.axis g) B₀.side i
  rw [edge_self,size,r.color]

/-! The initial restricted model retains the physical ID comparison invariant. -/
section
open scoped symmDiff

set_option maxHeartbeats 1450000 in
theorem Projection.begin_watched [NeZero n] [Fintype G]
    (src : Source K₀ costs (chosen m l.1) (chosen d l.2) τ₁ C₀ s₀ z₀)
    (ch : Branched.Chart K₀ costs (chosen m l.1) (chosen d l.2) L₀ z₀ R₁ pieces g₁ q₁ ι)
    (r : Ledger.Recipe B₀ (start z₀ 0) C₀ (Recording.label τ₁) s₀ r₀ m D₀ H₀ stack depth
      (Branched.ticket τ₁) R₀ ν P₀)
    (size : (start z₀ 0).1.1.1.1.1.2 = r₀) (h : 0 < H₀)
    (m₀ : Projection.Match n c (tables n r₀ D₀ H₀ (start z₀ 0)))
    (sync : InSync (layout τ₁) C₀ s₀ board)
    (inv : Projection.Inverse (start z₀ 0) C₀ (Recording.label τ₁) r₀ D₀ H₀ f)
    (names : Names (layout τ₁) b)
    (ink : Restart.Oriented (chosen m l.1) b board)
    (feas : Feasible K₀ costs L₀ (chosen m l.1) (chosen d l.2))
    (enc : Flip.Encodes panel.1 (Projection.exposed C₀ (Recording.label τ₁)
      (tables n r₀ D₀ H₀ (start z₀ 0)) f) (Stock.columns n (start z₀ 0))) :
    let x := start z₀ 0
    let y := trimmed n (tables n r₀ D₀ H₀ x) x
    let root := Bottom.readPin n y (Wedge.home R₁)
    Bound.Live (a₁:=l) τ₁ y c b root panel opt rank H N t₀ D₀ 0 ρ₀ x R₁
      g₁ q₁ (fun i => q₁ (ι i)) →
    let book := (Ledger.source n r₀ (tables n r₀ D₀ H₀ x)).issue F
    ∃ o : LowerFiles τ₁ B₀ P₀ x C₀ depth,
      Watched o.atlas K₀ costs L₀ (chosen m l.1) book (r₀ + Fintype.card V₀)
        l τ₁ c y root panel R₁ ∧
      Bound.Guided (a₁:=l) τ₁ y c root R₁ g₁ q₁ (fun i => q₁ (ι i)) := by
  intro x y root act book
  have z := Projection.scope_initial src ch act.stage
  obtain ⟨⟨o⟩,ids,⟨v₀,look⟩,sh,sp,cast,place⟩ :=
    Projection.floor_files src ch r size h m₀ sync inv names act.stage.image z
  have side : signs (Stock.columns n y) = s₀ := src.filed.trace.paint
  have time := Projection.clock_start r side act place
  obtain ⟨issued,base⟩ := o.seed r
  have rates := src.rates ch.ready
  have original : effective (Function.Embedding.refl _) c.virtual o.atlas.costs
      (leafPrice n (c.strip y)) = leafPrice n x := by
    funext i
    by_cases a : c.virtual i.val = true
    · rw [effective,ite_eq_left a]
      rfl
    rw [effective,ite_eq_right a]
    exact m₀.uncovered a
  rw [← original] at rates
  have colors : o.atlas.Lit (chosen m l.1)
      (fun i => Stock.columns n y ((layout τ₁).leg (i,false)) = true) := by
    intro i
    have h₁ : i ∈ chosen m l.1 ↔ s₀ ((layout τ₁).leg (i,false)) = 1 := by
      rw [← ink i,names.tip,← sync.axes]
      simp [shades,signs]
    rw [h₁]
    split
    · rw [← side]
      simp [signs]
    change _ ↔ B₀.side ((layout τ₁).leg (i,false)) = 1
    rw [r.color]
  exact ⟨o,⟨feas,rfl,colors,Function.Embedding.refl _,starter F B₀,chosen m l.1,_,_,rfl,issued,
    by rw [base,add_zero],fun _ => rfl,traced _ _,time,rates,o.table_rep r inv src.base enc.alt,
    look,enc⟩,Bound.Guided.first src ch r.verified r.rows m₀ inv act⟩

end

end NR53.Branched.Rescan.Period
