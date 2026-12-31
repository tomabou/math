import NR53.AgeOrder
import NR53.LadderOpeningRank

/-! The static scan supplies an injective bounded order on all axes. Its stable ties are harmless because all strict predecessor inequalities hold before sorting. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}
variable (prep : w.PreparedAt ρ Z rₐ r_b r_e Y₁ r_d Sₐ)
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}

def initialOrder (x : Cabinet F) (i : Fin n) := (byAge (litData x.1.1)).1 i.val

theorem seed_config (β : ℕ) : seedConfig (litData x.1.1) β = setup x n β := by
  unfold seedConfig
  rw [w.state.root.lit.length]
  rfl

theorem initial_rank :
    Function.Injective (initialOrder x : Fin n → ℕ) ∧ Ranked w.guide (initialOrder x) ∧
    w.Ranks (initialOrder x) (seedOrder (litData x.1.1)).2.2.1 ∧
    ∃ Z, w.Timetable (initialOrder x) Z := by
  let : Fintype H := Fintype.ofInjective R.hub (Function.LeftInverse.injective R.own)
  obtain ⟨a,b,c⟩ := by_age w.state.root.lit w.guide
  have r : Ranked w.guide (initialOrder x) := w.rekey_ranked a (fun i j _ _ => c i j)
  exact ⟨fun i j e => Fin.ext (b.inj i.isLt j.isLt e),r,
    fun i _ => ⟨rfl,b.place _ i.isLt⟩,w.timetables r⟩

theorem flag_seed (i : Fin n) (β : ℕ) (r : Mem ℕ) :
    ((seedPane (setup x n β) r).2.1 i.val).1 = true ↔ w.guide.active i := by
  simp only [seedPane,tab_in _ _ (show i.val < (setup x n β).2.2.1 from i.isLt)]
  exact w.setup_old β i

theorem first_time (β : ℕ) (g : w.FirstIn (initialOrder x) i j) :
    beginning (setup x n β) (byAge (litData x.1.1)).1 (markAt (contact x) i.val) =
      initialOrder x j := by
  let c := setup x n β
  let p := seedPane c (byAge (litData x.1.1)).1
  have u : initialOrder x j + 1 ≤ c.2.2.1+2 := by
    have l := (w.initial_rank.2.2.1 j g.active).2
    change _ ≤ n+2
    omega
  have z {k : ℕ} := groupStarts_lt (k:=k) (c₀:=c) (p:=p) (j:=markAt (contact x) i.val) (m:=n)
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    refine (z u).mpr ⟨_,j.isLt,(w.flag_seed j β (byAge (litData x.1.1)).1).mpr g.active,Nat.lt_succ_self _,?_⟩
    exact (w.date_eq β j i).mpr (w.same_cluster.mpr g.same)
  refine le_of_not_gt fun h => ?_
  obtain ⟨a,e,y,b,h⟩ := (z (Nat.le_of_succ_le u)).mp h
  let l : Fin n := ⟨a,e⟩
  exact g.before ⟨l,(w.flag_seed l β (byAge (litData x.1.1)).1).mp y,b,(w.date_eq β l i).mp h⟩

end Look
end NR53.Front
