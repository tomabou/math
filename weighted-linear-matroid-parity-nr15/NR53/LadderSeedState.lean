import NR53.LadderSeedRank
import NR53.LadderCarryCost
import NR53.LadderSavedParents
import NR53.AgeProgram

/-! A first-pass contact can be detected from two scalar entries. A column direction can hit only a row, so the rectangular scan suffices. -/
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
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}

def rawHit (i j : Fin n) :=
  w.guide.active j ∧ ((trimmed D x.1.1.1.2).B *ᵥ w.guide.vec j) i ≠ 0

theorem seed_probe (i j : Fin n) (β : ℕ) :
    Recall.probe (setup x n β) j.val i.val =
      ((trimmed D x.1.1.1.2).B *ᵥ w.guide.vec j) i := by
  have h (a b : Fin n) : edge (contact x).1 a.val b.val =
      (trimmed D x.1.1.1.2).B a b := w.state.root.lit.mat a b
  simp only [Recall.probe,setup,h,w.view.value,w.view.pin,Guide.vec,
    mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change _ = (trimmed D x.1.1.1.2).B i ⬝ᵥ Skew.axis F j -
    _ * ((trimmed D x.1.1.1.2).B i ⬝ᵥ Skew.axis F _)
  rw [dot_axis,dot_axis]

theorem seed_inserted (j : Fin n) (β : ℕ) :
    Recall.inserted (setup x n β) (seedOrder (litData x.1.1)) j.val = true ↔
      w.guide.active j := by
  simp only [Recall.inserted,Bool.and_eq_true,w.setup_old,seedOrder,and_true]

theorem seed_width_of_hit (i j : Fin n) (β : ℕ) (d : w.rawHit i j) :
    i.val < Recall.width (setup x n β) (seedOrder (litData x.1.1)) j.val := by
  have z := w.state.root.lit
  obtain ⟨q,t⟩ := z.mono
  have y := w.guide.parallel z.color (by intro b;simp) t j
  have l : w.dye i = !w.dye j := y.through z.color (by intro b;simp) i d.2
  rw [Recall.width,ite_eq_left ((w.seed_inserted j β).mpr d.1)]
  change i.val < if j.val < x.1.1.1.1.1.2 then n else x.1.1.1.1.1.2
  split
  · exact i.isLt
  next a =>
    have b := mt (w.side_of_row j).mp a
    exact (w.side_of_row i).mp (by rw [l];simp [b])

theorem raw_before (r : w.FirstIn ρ i j) (e : w.guide.velocity i = 1)
    (a : w.guide.active l) (t : ρ l < ρ j) :
    w.rawHit i l ↔ w.previous l i ≠ 0 := by
  rw [w.entry_contact r e a t,neg_ne_zero,rawHit,and_iff_right a]

end

/-! Pointwise minimum over all actual contact tests in the rectangular seed scan. -/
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

theorem seed_step (i j : Fin n) (β : ℕ) (p : Recall.Label → Prop)
    (h : MinOf p (Recall.table (setup x n β)
      (seedOrder (litData x.1.1)) j.val i.val)) :
    let c := setup x n β
    let r := seedOrder (litData x.1.1)
    MinOf (fun y => p y ∨ w.rawHit i j ∧
      y = (initialOrder x j+2,j.val+2))
      (Recall.table c r (j.val+1) i.val) := by
  dsimp only
  rw [Recall.table_step]
  split
  next e =>
    refine h.split ?_
    have u := (w.seed_inserted j β).mp
      (by unfold Recall.width at e;split at e <;> first | assumption | omega)
    rw [Recall.candidate,w.seed_probe]
    split
    next l => exact .inl ⟨rfl,fun _ a => a.1.2 l⟩
    next l =>
      exact .inr ⟨⟨⟨u,l⟩,rfl⟩,Nat.succ_pos _,fun _ d => d.2.symm ▸ le_rfl⟩
  next e =>
    apply h.transfer
    exact fun _ => (or_iff_left fun d => e (w.seed_width_of_hit i j β d.1)).symm

theorem seed_table (i : Fin n) (β : ℕ) :
    let c := setup x n β
    MinOf (fun y => ∃ j : Fin n, w.rawHit i j ∧ y = (initialOrder x j+2,j.val+2))
      (Recall.table c (seedOrder (litData x.1.1)) n i.val) := by
  let c := setup x n β
  let r := seedOrder (litData x.1.1)
  let P := fun (m : ℕ) (y : Recall.Label) =>
    ∃ j : Fin n, j.val < m ∧ w.rawHit i j ∧
      y = (initialOrder x j+2,j.val+2)
  have h (m : ℕ) (d : m ≤ n) : MinOf (P m) (Recall.table c r m i.val) := by
    induction m with
    | zero => exact .inl ⟨rfl,by simp [P]⟩
    | succ m ih =>
      apply (w.seed_step i ⟨m,d⟩ β (P m)
        (ih (Nat.le_of_succ_le d))).transfer
      intro y
      constructor
      · rintro (⟨j,a,q⟩|q)
        · exact ⟨j,Nat.lt_succ_of_lt a,q⟩
        · exact ⟨_,Nat.lt_succ_self _,q⟩
      rintro ⟨j,a,q⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|l
      · exact .inl ⟨j,l,q⟩
      · exact .inr ((show j = ⟨m,d⟩ from Fin.ext l) ▸ q)
  exact (h n le_rfl).transfer fun y => by simp [P]

end

/-! Initialize valid parent codes for every passive axis by clipping the minimum at its own first post. The initial memory works for every base order. -/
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

variable (rOpen : w.FirstIn (initialOrder x) i j) (e : w.guide.velocity i = 1)
include rOpen e

theorem initial_minimum (lb : Recall.Label)
    (a : MinOf (Below (initialOrder x j+2) (fun y => ∃ l : Fin n,
      w.rawHit i l ∧ y = (initialOrder x l+2,l.val+2))) lb) (q : w.oldRow i = 0) :
    (lb.2 ≠ 0 → w.ParentCode (initialOrder x) (initialOrder x j) i lb.2) ∧
    (w.formerHit (initialOrder x) (initialOrder x j) i → lb.2 ≠ 0) := by
  rcases a with ⟨rfl,d⟩|⟨⟨⟨l,h,rfl⟩,t⟩,_,d⟩
  · refine ⟨fun m => (m rfl).elim,?_⟩
    rintro (a|⟨l,b,s,t⟩)
    · exact (a q).elim
    exact (d _ ⟨⟨l,(w.raw_before rOpen e b s).mpr t,rfl⟩,Nat.add_lt_add_right s 2⟩).elim
  have u : initialOrder x l < initialOrder x j := Nat.lt_of_add_lt_add_right t
  refine ⟨fun _ => .inr ⟨q,l,h.1,u,rfl,(w.raw_before rOpen e h.1 u).mp h,?_⟩,
    fun _ => Nat.succ_ne_zero _⟩
  intro l' h' t'
  by_contra m
  have v := t'.trans u
  exact (Nat.add_lt_add_right t' 2).not_ge
    (d _ ⟨⟨l',(w.raw_before rOpen e h' v).mpr m,rfl⟩,Nat.add_lt_add_right v 2⟩)

theorem seed_code (β : ℕ) :
    let k := seedMemo (litData x.1.1) (setup x n β) (seedOrder (litData x.1.1)) i.val
    (k ≠ 0 → w.ParentCode (initialOrder x) (initialOrder x j) i k) ∧
    (w.formerHit (initialOrder x) (initialOrder x j) i → k ≠ 0) := by
  have h : (litData x.1.1).2.2.2 i.val = w.oldRow i := by
    rw [w.input_contact e];exact w.state.root.lit.input i
  dsimp only
  rw [seedMemo,tab_in _ _ (show i.val < (setup x n β).2.2.1 from i.isLt),seedCode,h]
  split
  next b =>
    have l : beginning (setup x n β) (seedOrder (litData x.1.1)).2.1
        (markAt (setup x n β).1 i.val) = initialOrder x j := w.first_time β rOpen
    rw [l]
    exact w.initial_minimum rOpen e _ ((w.seed_table i β).below _) b
  next b => exact ⟨fun _ => .inl ⟨rfl,b⟩,fun _ => one_ne_zero⟩

omit rOpen e in
theorem seed_parents (β : ℕ) (base : Mem ℕ) :
    w.Memorized (initialOrder x) base (Front.seed (litData x.1.1) β).2.2 := by
  simp only [Front.seed,w.seed_config]
  constructor
  · intro i N p d e h
    obtain ⟨j,rOpen,rfl⟩ := w.first_in p d
    exact (w.seed_code rOpen e β).1 h
  intro i N p d e h
  obtain ⟨j,rOpen,rfl⟩ := w.first_in p d
  exact ⟨i,rfl,e,le_rfl,(w.seed_code rOpen e β).2 h⟩

end

/-! The program input includes the actual office left by the ranked scan. Output is exactly the next state data, and every component required to infer the next timetable and memory is verified. -/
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
variable {prog : Code F (RankInput F) (Cursor F)} {cost : ℕ}
  (current : w.Computed prog C d ρ Z rₐ r_b Y₁ r_d Sₐ V u v fₐ b t t' a cost)

def carryInput (x : Cabinet F) (n : ℕ) (p : Mem ℕ) (f : Cursor F) : CarryInput F :=
  (litData (hopBack x).1.1,logFactor n,p,f)

include prep current

theorem carried_eq :
    carryNext (carryInput x n r_b fₐ) = (setup (hopBack x) n (logFactor n),
      mapFor x n fₐ,savedParents x n r_b fₐ) := by
  simp only [carryInput,carryNext,w.revealed_rank prep current,savedParents]

include nextLook

theorem carried_price :
    carryBill (carryInput x n r_b fₐ) ≤ 3*((n+1)*(logFactor n+1)+ratePairs n x) := by
  simp only [carryBill,carryInput,w.revealed_rank prep current]
  have y := w.extra_bound prep.ranked prep.times nextLook current.exactScan
    current.finalState.state.writes.toCurrent (logFactor n)
  have r := w.reveal_bound
  unfold mapFor
  dsimp only at y
  nlinarith

structure Carries (v : Delayed.Desk F w.peel.Tops (Fin n)) (p : Mem ℕ)
    (z : Carried F) : Prop where
  map : z.1 = setup (hopBack x) n (logFactor n)
  inj : Function.Injective (w.nextOrder nextLook v)
  rank : Ranked nextLook.guide (w.nextOrder nextLook v)
  index : nextLook.Ranks (w.nextOrder nextLook v) z.2.1.2.2.1
  time : ∃ Z', nextLook.Timetable (w.nextOrder nextLook v) Z'
  memo : nextLook.Memorized (w.nextOrder nextLook v) p z.2.2

theorem carried :
    w.Carries nextLook v r_b (carryNext (carryInput x n r_b fₐ)) := by
  rw [w.carried_eq prep current]
  obtain ⟨k,g,r,t,_⟩ := w.ranked_again prep nextLook current
  exact ⟨rfl,k,g,r,t,w.saved_parents prep nextLook current⟩

end

/-! A single execution initializes the ranked scan state from the given rectangular matrix, hub assignment and source, before the first stopping time. -/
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

structure Initialized (ρ : Fin n → ℕ) (base : Mem ℕ) (z : Carried F) : Prop where
  map : z.1 = setup x n (logFactor n)
  inj : Function.Injective ρ
  rank : Ranked w.guide ρ
  index : w.Ranks ρ z.2.1.2.2.1
  time : ∃ Z, w.Timetable ρ Z
  memo : w.Memorized ρ base z.2.2

theorem initialized (base : Mem ℕ) :
    w.Initialized (initialOrder x) base (Front.seed (litData x.1.1) (logFactor n)) := by
  obtain ⟨a,b,c,d⟩ := w.initial_rank
  exact ⟨w.seed_config _,a,b,c,d,w.seed_parents _ base⟩

theorem Initialized.prepare {z : Carried F} (h : w.Initialized ρ r_e z)
    (p : w.PriorityRule Y₁ r_e r_b)
    (s : w.ShiftsCorrect Sₐ) :
    ∃ Z', w.PreparedAt ρ Z' z.2.1.2.2.1 r_b r_e Y₁ z.2.2 Sₐ := by
  obtain ⟨Z',t⟩ := h.time
  exact ⟨Z',h.rank,t,h.inj,h.index,p,h.memo,s⟩

include nextLook in
theorem Carries.initialized {z : Carried F} (h : w.Carries nextLook v r_b z)
    (e : ∀ i j : Fin n, nextLook.parts.ofAxis i = nextLook.parts.ofAxis j →
      nextLook.guide.velocity i = 1 → nextLook.guide.velocity j = 1 →
      r_b i.val ≤ r_b j.val → r_e i.val ≤ r_e j.val) :
    nextLook.Initialized (w.nextOrder nextLook v) r_e z :=
  ⟨h.map,h.inj,h.rank,h.index,h.time,Memorized.transfer nextLook h.memo e⟩

omit w in
theorem initial_machine (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Data F × ℕ) (Carried F)) (C : ℕ),
      ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
        {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P),
      ∃! y : Carried F × ℕ,
        Returns p (litData x.1.1,logFactor n) y.1 y.2 ∧
        (∀ base, w.Initialized (initialOrder x) base y.1) ∧
        y.2 ≤ C*((n+1)*(x.1.1.1.1.1.2+1)) := by
  obtain ⟨p,C,v⟩ := seed_program F
  refine ⟨p,C,?_⟩
  intro n U H inst D R x P w
  obtain ⟨y,⟨e,h,b⟩,_⟩ := v (litData x.1.1) (logFactor n)
  rw [w.state.root.lit.length] at b
  refine ⟨y,⟨e,by rw [h];exact w.initialized,b⟩,fun z a => ?_⟩
  exact a.1.symm.trans e

end

end Look

end NR53.Front
