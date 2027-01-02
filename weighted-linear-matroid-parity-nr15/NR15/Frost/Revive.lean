import NR15.Frost.Recall
import NR15.Frost.Cache
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

set_option quotPrecheck false
local notation "mˣ" => Front.climb z
local notation "x₀" => ((Front.climb z,d₀,v) : RowBook F)
local notation "b₀" => (Repair.printed z).1.2
local notation "ρ₀" => (fun i : Fin n => d₀ i.val)

local notation "x₁" => ((m₁,d₀,v) : RowBook F)

theorem same_inner (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v)
    (a : Alike d₀ mˣ m₁) (i j : Fin n) (q : i.val < b₀) :
    recover (renewed x₁) i.val j.val = fromInside mˣ.1.1.1.1 mˣ.2 i.val j.val := by
  have t : frozen (renewed x₁) i.val = frozen x₀ i.val := (a.jump (v:=v) _).symm
  by_cases h : frozen x₀ i.val = true
  · rw [← frozen_eq w e i j q h,recover,recover,t,ite_eq_left h,ite_eq_left
      (show frozen (renewed x₀) i.val = true from h)]
    have l := a.update (v:=v)
    have l' : (renew x₀).2 = (renew x₁).2 := congrArg Prod.snd l
    refine if_congr ?_ (if_congr ?_ rfl ?_) rfl
    · dsimp only [pos,renewed];rw [a.entry]
    · dsimp only [renewed];rw [(a.dark i.val).head,(a.dark j.val).head]
    · dsimp only [renewed];rw [l']
  rw [recover,t,ite_eq_right h]
  change fromInside m₁.1.1.1.1 m₁.2 i.val j.val = _
  rw [fromInside,fromInside,← a.flag,← a.entry]
  split
  next b =>
    have l : d₀ i.val ≤ (mˣ.2 i.val).2.2.1 := by
      rw [w.pushed]; exact (e i).depth (i:=i) rfl
    have t₀ : d₀ i.val ≠ (mˣ.2 i.val).2.2.1 :=
      fun p => h ((Bool.and_eq_true _ _).mpr ⟨b,decide_eq_true p⟩)
    rw [(a.dark _).top (lt_of_le_of_ne l t₀)]
  rfl

theorem Alike.undo_row (a : Alike d₀ m₀ m₁) (i : ℕ) :
    scaleBack m₀.2 i = scaleBack m₁.2 i := by
  rw [scaleBack,scaleBack,a.flag,(a.dark i).value]

theorem revive (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v)
    (a : Alike d₀ mˣ m₁) (i j : Fin n) (q : i.val < b₀) :
    retrieve (renewed x₁) i.val j.val = undoAt mˣ.1.1.1.1 mˣ.2 i.val j.val := by
  rw [retrieve,same_inner w e a i j q]
  change undoAt m₁.1.1.1.1 m₁.2 i.val j.val -
    fromInside m₁.1.1.1.1 m₁.2 i.val j.val + _ = _
  rw [undoAt,undoAt,add_sub_cancel_left,add_comm,← a.entry,← a.undo_row,← a.undo_row]


end NR15.Frost
