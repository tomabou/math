import NR15.Root.DisplayLamps
import NR15.Root.RealmPassage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault Carrier Port
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {z₀ z₁ : Notes F} {p₀ q₀ k₀ : ℕ}

open NR15.Root.Display
variable {e : ℕ → Hall.Role (Axis I Y) F} {R V H P : Finset ℕ} {j₀ : ℕ}
  {B₀ : Gate.Board} {Y₀ : Cards F} {r : ℕ → ℕ} {τ : ℕ}

variable (w : Claim (remaining M o a U) rank o a S D h (W \ U) R V e i x P)
    (d : Delivered (remaining M o a U) rank o a S (W \ U) V e i x P b Z)
    (pre : Record M W U o a rank γ id v y₀)
    (post : Record M W (U ∪ Z) o b rank γ id v y₁)
include w d pre post
local notation "afterS" => activeSet rank o b S
local notation "afterH" => activeOwner rank o b S
local notation "points" => pair (pivot I o a i) x
local notation "ι" => slot v id
local notation "shade" => color γ
local notation "worldA" => afterS ∪ namesOf Y ((W \ U) \ Z)
local notation "beforeK" => remaining M o a U
local notation "afterK" => remaining M o b (U ∪ Z)

theorem Claim.force (nc : NoCycle (remaining M o o ∅) rank o o) (ra : Hall.Range V e)
    (y : Hall.Light R V (Hall.logical beforeK e (Hall.incoming e)) H)
    (panel : Panel ι shade (capacity v) z₀ e H (V ∩ H) r B₀)
    (label : Labels ι shade (capacity v) e H r B₀ Y₀)
    (focus : Focus B₀ (Pipe.plus r H) τ) (size : ∀ j ∈ Pipe.plus r H, j < l)
    (lim : τ < n) (picks : Stack.Lists s P) :
    Force beforeK afterK h afterH (priority I rank) (convert I Y) S (namesOf Y (W \ U))
      afterS (worldA) R V e points P H ι shade (capacity v) z₀ r B₀ Y₀ (lamps v y₁) l τ n s := by
  have k := w.passage d pre.first (pre.trace.regular pre.first) (disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a))
    pre.alt ra (post.trace.no_cycle pre.first nc)
  have u := active_realm rank o b S
  have c := w.realm.slice subset_union_left w.file.yard.all
  refine ⟨k,y,panel,label,focus,size,lim,picks,?_,?_,?_,?_⟩
  · intro j p q
    have a := w.file.valid j p
    have h := w.file.bounded j p (w.file.atPin (w.file.sub p))
    refine post.test_lamp h c ?_
    obtain ⟨_,_,_,r⟩ := Hall.Valid_second a q
    rw [r] at a
    rw [Hall.out,r,Hall.Role.pin,(a.1.2 _).mp a.2.1]
    exact a.2.2
  · intro j p q
    exact post.owner_lamp (k.star p q).2.1 u
  · exact fun _ d _ y => post.inj (post.stock b (U ∪ Z) (world_sub (realm_world u d)))
      (post.stock b (U ∪ Z) (world_sub (realm_world u y)))
  have q := (pre.real (pre.stock a U (world_sub
    (realm_world w.realm (mem_union_right _ w.arm))))).1
  unfold capacity
  omega

end NR15.Root.Board
