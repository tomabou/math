import NR53.LadderPassage
import NR53.ReserveBinSum
import NR53.ReserveRankProgram

/-! Cost for a whole scan. Each list contributes once at its final length, with separate charges for the small children and for tests done after admission. -/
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

section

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

def rankedInput (n : ℕ) (x : Cabinet F) (d : Alarm.Record) (β : ℕ)
    (r p : Mem ℕ) (Y : Mem Bool) (old : Mem ℕ) (S : Shifts F) : RankInput F :=
  (setup x n β,litData (hopBack x).1.1,d,r,p,Y,old,S)

def rankVolume (n β ties fan light a : ℕ) :=
  100*((n+ties+fan+1)*(β+1)^2 + light + a*(β+1))

omit w in
theorem rank_arith (n β ties fan light a : ℕ) :
    4*(n*(β+1)) + 2*(Reserve.overhead β*(fan+(2*ties+2*fan+6*n)*(β+1))) +
    changeBill β a + (2*ties+2*fan + 2*light + 8*(n*(β+1)) + (n+1)) +
    (n+2) + n + ties + 1 ≤ rankVolume n β ties fan light a := by
  unfold rankVolume changeBill Reserve.overhead
  ring_nf
  omega

theorem pool_start (d : Alarm.Record) (β : ℕ) :
    pool n x β (noPins (startCursor x d)) ≤ 4*(n*(β+1)) := by
  change 2*((0+2*unscanned (shelf x) n (fun _ => false))*(β+1)) +
    (0*(β+1)+0*(β+1)) ≤ 4*(n*(β+1))
  have h := Nat.mul_le_mul_right (β+1) (w.shelf_le (fun _ => false))
  rw [zero_add,zero_mul,add_zero,add_zero,Nat.mul_assoc]
  omega

theorem volume_at (hist : w.Passage d β ρ Z V rₐ r_b
      (rules n x β d r_b Y₁ r_d Sₐ) (n+1) v fₐ b t a)
    (f₀ : w.Account d β Set.univ v fₐ.1.2 b V)
    (s : v.next ≤ n+2) (fan : ℕ) (l : orderedCost (setup x n β) v.L ≤ fan) :
    passCost (rankedInput n x d β rₐ r_b Y₁ r_d Sₐ) t ≤
      rankVolume n β d.1 fan (lightCost (setup x n β) Y₁) a := by
  let c := rules n x β d r_b Y₁ r_d Sₐ
  have h := Passage.bill w hist
  have q := (seed_more _ _).trans f₀.lists
  have i : ∑ j ∈ range (n+1), Reserve.allowance c fₐ (rankBin x n β rₐ j) ≤
      2*d.1+2*fan + 2*lightCost (setup x n β) Y₁ + 8*(n*(β+1)) + (n+1) :=
    (allowance_sum (zₐ:=fₐ) q c (clockOf (setup x n β) rₐ) (n:=n) rfl (n+1)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 l) _) _) _) _)
  have g : earnings n x β (noPins fₐ) v.L b ≤
      2*(Reserve.overhead β*(fan+(2*d.1+2*fan+6*n)*(β+1))) := by
    have u := f₀.bound
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
      ((credit_bound (k:=b) _ f₀.lists).trans (Nat.add_le_add l
        (Nat.mul_le_mul_right (β+1) (by omega)))))
  have r := w.pool_start d β
  change t+n+d.1+1 ≤ _
  refine le_trans ?_ (rank_arith n β d.1 fan (lightCost (setup x n β) Y₁) a)
  dsimp only [c] at i
  omega

end

/-! Uniform code for one boundary scan given the array invariants. In particular there is no tape, guessed trace or timetable among the machine inputs. -/
section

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

structure Computed (prog : Code F (RankInput F) (Cursor F)) (C : ℕ) (d : Alarm.Record)
    (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (r p : Mem ℕ) (Y : Mem Bool) (old : Mem ℕ) (S : Shifts F) (V : w.afterHubs.Resolution)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (f : Cursor F) (b k t a cost : ℕ) : Prop where
  history : w.Passage d (logFactor n) ρ Z V r p
    (rules n x (logFactor n) d p Y old S) (n+1) v f (b+k) t a
  exactScan : w.Entire ρ Z n u v b k
  finalState : w.Account d (logFactor n) Set.univ v f.1.2 (b+k) V
  result : Returns prog (rankedInput n x d (logFactor n) r p Y old S) f cost
  terminal : ∀ z, (∃ T, w.afterHubs.success z T) ↔ ∃ i, v.L.used i ∧ z ⬝ᵥ v.L.v i ≠ 0
  time : cost ≤ C*passCost (rankedInput n x d (logFactor n) r p Y old S) t

omit w in
theorem ranked_machine (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (RankInput F) (Cursor F)) (C : ℕ),
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P)
      {π : Alarm.Plan} {d : Alarm.Record}, Output π x d →
      ∀ {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {r p base : Mem ℕ}
        {Y : Mem Bool} {old : Mem ℕ} {S : Shifts F},
        w.PreparedAt ρ Z r p base Y old S → ∀ (V : w.afterHubs.Resolution),
        ∃ u v f b k t a cost, w.Computed prog C d ρ Z r p Y old S V u v f b k t a cost ∧
          ∀ fan, orderedCost (setup x n (logFactor n)) v.L ≤ fan →
            cost ≤ C*rankVolume n (logFactor n) d.1 fan
              (lightCost (setup x n (logFactor n)) Y) a := by
  obtain ⟨prog,C,h⟩ := Reserve.rank_program F
  refine ⟨prog,C,?_⟩
  intro n U H inst D R x P w π d e ρ Z r p base Y old S prep V
  obtain ⟨u,v,f,b,k,t,a,hist,d₀,f₀⟩ := w.all_ranks prep V e
  obtain ⟨y,⟨eq,rfl,c⟩,_⟩ := h (rankedInput n x d (logFactor n) r p Y old S)
    f t (logFactor_pos n) w.next.root.lit.length.le (Passage.sequence w hist)
  have z := w.scan_closed prep.ranked prep.times V d₀
  refine ⟨u,v,y.1,b,k,t,a,y.2,⟨hist,d₀,f₀,eq,z.1.terminal,c⟩,fun fan l => ?_⟩
  exact c.trans (Nat.mul_le_mul_left C (w.volume_at hist f₀
    (w.scan_stamps prep.ranked prep.times d₀).2 fan l))

theorem ranked_fan (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
    (e : w.Entire ρ Z n u v b t) (β : ℕ) (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z) :
    orderedCost (setup x n β) v.L ≤ 3*ratePairs n x := by
  rw [w.ordered_trials]
  exact (Nat.le_add_right ..).trans (w.scan_payment g s₀ nextLook e)

end

end Look

end NR53.Front
