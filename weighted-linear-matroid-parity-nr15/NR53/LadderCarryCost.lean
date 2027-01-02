import NR53.LadderRevealRank
import NR53.RecallSaveCost

/-! One uniform program computes both arrays from the actual cursor. Its bill includes every directory traversal, scalar normalization and rank compression. -/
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
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)

abbrev RevealInput (F : Type) := Data F × ℕ × Cursor F

def revealBill (d : Data F) (k : ℕ) := (d.1.1+1)*(k+1)+d.1.2

omit w in
theorem reveal_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (RevealInput F) (Reserve.Config F × RankMap)) (C : ℕ),
      ∀ (d : Data F) (k : ℕ) (f : Cursor F),
        ∃! y : (Reserve.Config F × RankMap) × ℕ, Returns p (d,k,f) y.1 y.2 ∧
          y.1 = revealRank d k f ∧ y.2 ≤ C*revealBill d k := by
  let T := fun j : RevealInput F => (revealBill j.1 j.2.1:ℝ)
  let X := fun j : RevealInput F => j
  have h : Budget T := fun j => by
    simp only [T,revealBill,Nat.cast_add,Nat.cast_one,Nat.cast_mul];nlinarith
  have m (i) : ((X i).1.1.2:ℝ) ≤ T i := by
    simp [X,T,revealBill]; positivity
  have b (i) : ((X i).1.1.1:ℝ)*(((X i).2.1:ℝ)+1) ≤ T i := by
    simp only [X,T,revealBill,Nat.cast_add,Nat.cast_one,Nat.cast_mul];nlinarith
  have e (i) : ((X i).1.1.1:ℝ) ≤ T i :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (show (1:ℝ) ≤ (X i).2.1+1 by simp)).trans (b i)
  have a := Paid.input (F:=F) (a:=X) (T:=T)
  have r := paid_publish a.snd.snd.fst.snd.fst.fst a.fst a.snd.fst h m b
  have c := r.pair (a.fst.fst.snd.pair (a.fst.fst.fst.pair a.snd.fst))
  obtain ⟨p,C,v⟩ := c.pair (paid_rankMap c a.snd.snd.fst.snd.fst.fst.fst.fst h e)
  refine ⟨p,C,fun d k f => ⟨p.run (d,k,f),⟨rfl,(v (d,k,f)).1,?_⟩,fun _ a => a.1.symm⟩⟩
  exact_mod_cast (show ((p.run (d,k,f)).2:ℝ) ≤ C*(revealBill d k:ℝ) from (v (d,k,f)).2)

theorem reveal_bound :
    revealBill (litData (hopBack x).1.1) (logFactor n) ≤ 2*(n+1)*(logFactor n+1) := by
  rw [revealBill,w.next.root.lit.length]
  nlinarith [w.next.root.lit.bound]

end

/-! Compute the next map, the compact rank array and the parent memory in one program. The extra work is measured by the actual insertion mask. -/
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
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}

abbrev CarryInput (F : Type) := Data F × ℕ × Mem ℕ × Cursor F
abbrev Carried (F : Type) := Reserve.Config F × RankMap × Mem ℕ

def carryNext (a : CarryInput F) : Carried F :=
  let b := revealRank a.1 a.2.1 a.2.2.2
  (b.1,b.2,Recall.save b.1 b.2 a.2.2.1 a.2.2.2.1.2.1.1)

def carryBill (a : CarryInput F) :=
  let b := revealRank a.1 a.2.1 a.2.2.2
  revealBill a.1 a.2.1 + tableWork b.1 b.2

omit w in
theorem carry_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (CarryInput F) (Carried F)) (C : ℕ), ∀ a : CarryInput F,
        ∃! y : Carried F × ℕ, Returns p a y.1 y.2 ∧ y.1 = carryNext a ∧
          y.2 ≤ C*carryBill a := by
  let T := fun i : CarryInput F => (carryBill i:ℝ)
  let f := fun i : CarryInput F => revealRank i.1 i.2.1 i.2.2.2
  have h : Budget T := fun i => by
    simp only [T,carryBill,revealBill,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith
  obtain ⟨p,c,v⟩ := reveal_program F
  have y : Paid F (fun i : CarryInput F => (i.1,i.2.1,i.2.2.2)) f T := by
    refine ⟨p,c,fun i => ?_⟩
    obtain ⟨z,⟨e,d,b⟩,_⟩ := v i.1 i.2.1 i.2.2.2
    change p.run _ = z at e
    rw [e]
    have r : z.2 ≤ c*carryBill i := b.trans (Nat.mul_le_mul_left c (Nat.le_add_right _ _))
    exact ⟨d,by unfold T; exact_mod_cast r⟩
  have a := Paid.input (a:=fun i : CarryInput F => i) (F:=F) (T:=T)
  have b := (a.fst.pair (a.snd.fst.pair a.snd.snd.snd)).seq y
  have m (i : CarryInput F) : (tableWork (f i).1 (f i).2:ℝ) ≤ T i :=
    Nat.cast_le.mpr (Nat.le_add_left ..)
  have g (i : CarryInput F) : ((f i).1.2.2.1:ℝ)*(((f i).1.2.2.2:ℝ)+1) ≤ T i := by
    change (i.1.1.1:ℝ)*((i.2.1:ℝ)+1) ≤ _
    simp only [T,carryBill,revealBill,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith
  have r := paid_save b.fst b.snd a.snd.snd.fst a.snd.snd.snd.fst.snd.fst.fst h m g
  obtain ⟨q,C,d⟩ := b.fst.pair (b.snd.pair r)
  refine ⟨q,C,fun a => ⟨q.run a,⟨rfl,(d a).1,?_⟩,fun _ b => b.1.symm⟩⟩
  exact_mod_cast (show ((q.run a).2:ℝ) ≤ C*(carryBill a:ℝ) from (d a).2)

end

end Look

end NR53.Front
