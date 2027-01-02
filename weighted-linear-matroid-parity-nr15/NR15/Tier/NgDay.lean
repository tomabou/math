import NR15.Tier.NeDay
import NR15.Tier.NfDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks


open NR15.Flag.Macro.Migrate
open NR53.Wedge.Spin.Deferred.Ledger NR53.Branched.Rescan.Period NR15.Root.Mid NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [NeZero n]
  {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))} {D : I → Act F n}
  {book : Binder F} {side : EntryData F} {E : Mem ℕ} {deck : Deck F}
  {g : Part F n} {w : Fin t.pairs → ℤ}


open NR15.Flag.Lookahead NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Tune
open NR15.Tenure NR15.Marks NR15.Terrain
variable {a : Design} {ℓ w₀ j₀ T₀ k₀ L₁ B₀ : ℕ} {gate : Set (Fin n) → Prop}
    {clocks₁ : Mem ℕ} {x₀ y₀ j₁ : Mem Bool} {out : Direct.Storage F}

variable {g₁ : Part F n} {solver : Tools F δ}
local notation "U₀" => shadow t b K
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "S₁" => (Snapshot.live (Port.view t b))
local notation "c₀" => markedCost t.charge (Z₀)
local notation "D₀" => (Snapshot.dual (Port.view t b))

local notation "h₀" => Terrain.pitch a t w₀ d
local notation "T₁" => a.target (radius t) w₀ ℓ
local notation "B₁" => Terrain.bid a t w₀
local notation "P₁" => a.P (radius t)
local notation "x₄" => choice y y₀ b
local notation "Y₀" => oldMark t.pairs y₀
local notation "J₁" => oldMark t.pairs j₁
local notation "k₁" => 2*distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀)
local notation "L₂" => Pop.totalCost (Terrain.pitch a t w₀ d) i
  (distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀))


def openedClocks (t : Stage F) (h : Pitch) (i T : ℕ) (clocks : Mem ℕ) (b : Port.Book F)
    (j : Mem Bool) :=
  revise h.d i (Restore.effort h t.pairs i T b.1.1 j b.2.2.1) clocks

set_option maxHeartbeats 2200000 in
theorem opened
    (solver : Tools F δ) (floor : Floor a t w₀ n d) (well : Well t b K)
    (fresh : NR15.Tenure.Fresh P₁ a.d clocks)
    (above : i < a.d) (reach : i+1 ≤ ℓ+a.D) (last : latest P₁ clocks a.d ≤ i)
    (pos : 0 < (S₁).card) (bound : (S₁).card ≤ w₀)
    (small : distance X₀ Y₀ ≤ a.upper R)
    (stop : Lookahead.count X₀ Y₀ Z₀ ≤ a.f R * max (T₁) (Lookahead.count X₀ J₁ Z₀))
    (entry : Pop.Landing (n:=n) h₀ i clocks S₀ A c₀ D₀ X₀ J₁ Y₀ S₁ b.2.2.2
      (2*(U₀).amount t.charge) y) :
    let out := Restore.apply solver.ex solver.solver h₀ n t.pairs i T₁ b.1.1 j₁ x₄
    let c₁ := openedClocks t h₀ i T₁ clocks b j₁
    Restore.Admitted solver.ex solver.solver δ h₀ n t.pairs i T₁ B₁ k₁ L₂ b.1.1 j₁ x₄ ∧
    NR15.Tenure.Fresh P₁ a.d c₁ ∧ out.1.2 = y.2 ∧
      ∃ task : Reprice.Task (Ordinary.Name t.pairs S₀) n,
        Progress (t:=t) h₀ (i+1) c₁ task b K J₁ Y₀ out (a.f R) T₁ ((P₁)^ℓ) := by
  obtain ⟨task,I,c,d₁,k,O,D,book,side,j,g,gate,init,r,acct,pre,inv⟩ := entry
  have use : T₁ < eligible t.pairs b.1.1 j₁ b.2.2.1 →
      Restore.Conditions h₀ n t.pairs i B₁ :=
    inspectable floor above reach small pre.stable
  let c₁ := openedClocks t h₀ i T₁ clocks b j₁
  have fresh₁ : NR15.Tenure.Fresh P₁ a.d c₁ := by
    apply NR15.Tenure.fresh last (a.Ppos _)
    change Restore.effort h₀ t.pairs i T₁ b.1.1 j₁ b.2.2.1 ≤ 1 + (h₀).P^i
    unfold Restore.effort
    split <;> omega
  have fits := passage_room (i:=i) (pitch_valid a t w₀ d) fresh above
  obtain ⟨adm,read,terms,deck,_,z₀,after⟩ :=
    Restore.stage (ex:=solver.ex) («x₄»:=x₄) (w₁:=t.charge) (T₀:=T₁)
      (clocks₁:=c₁) (minimum floor i) use fresh Restore.enough fits init r rfl pre
      rfl rfl inv (fun _ h => h) (le_refl (k₁)) solver.issuer solver.hot solver.pos
  refine ⟨adm,fresh₁,deck,task,?_⟩
  refine opening_result (i:=i+1) (w₀:=w₀) (q:=(P₁)^ℓ) well r acct pre.visible
    pre.stable pos bound stop ?_ ?_ z₀ after
  · exact congrArg (oldMark t.pairs) read
  exact (congrArg (oldMark t.pairs) terms).trans
    (inspect_eq pre.stable (T:=T₁) (x:=b.1.1) (j:=j₁) (z:=b.2.2.1) rfl rfl rfl)

end NR15.Anchor
