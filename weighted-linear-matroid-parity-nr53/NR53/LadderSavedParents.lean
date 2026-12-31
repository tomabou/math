import NR53.LadderHighestRank
import NR53.LadderProbeExtra
import NR53.LadderExtraWork
import NR53.RecallSave

/-! Classify the contents of each scalar memory cell. Stored parents are exact on all selected axes, including contacts exposed only by a new insertion. -/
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
variable {prog : Code F (RankInput F) (Cursor F)} {cost : ℕ}
  (current : w.Computed prog C d ρ Z rₐ r_b Y₁ r_d Sₐ V u v fₐ b t t' a cost)
open Reserve.Recall
variable (r₀' : nextLook.FirstIn (w.nextOrder nextLook v) i j)
  (e : nextLook.guide.velocity i = 1)

def recallAt (x : Cabinet F) (n : ℕ) (p : Mem ℕ) (f : Cursor F) (i : ℕ) :=
  let c := setup (hopBack x) n (logFactor n)
  let r := mapFor x n f
  answerAt c r p f.1.2.1.1 (Recall.table c r n) i

def savedParents (x : Cabinet F) (n : ℕ) (p : Mem ℕ) (f : Cursor F) :=
  Recall.save (setup (hopBack x) n (logFactor n)) (mapFor x n f) p f.1.2.1.1

omit w in
theorem saved_parent_at (i : Fin n) :
    savedParents x n r_b fₐ i.val = (recallAt x n r_b fₐ i.val).2 :=
  tab_in 0 (fun j => (recallAt x n r_b fₐ j).2) i.isLt

include nextLook current

theorem recall_at (i : Fin n) :
    let y := v.M (w.afterHubs.ofAxis i)
    let c := setup (hopBack x) n (logFactor n)
    let r := mapFor x n fₐ
    let a := Recall.table c r n i.val
    recallAt x n r_b fₐ i.val =
      if Chosen nextLook.guide v.M i then
        sooner (mainLabel n y.time fₐ.1.2.1.1.1.2.1) a
      else if r_b y.pin.val < r_b i.val then
        Recall.limit (r.2.1 (w.childHub i).val + 2) a else Recall.none := by
  have p : (contact (hopBack x)).1.2.1 i.val = (w.childHub i).val :=
    w.next.root.lit.hub _
  have t := current.finalState.state.card_eq i
  simp only [recallAt,answerAt,Recall.resolve,setup,t,title,Bool.or_eq_true,
    decide_eq_true_eq,Fin.val_inj,p,nextLook.view.full,Chosen]
  split
  · rename_i h
    exact (ite_eq_left h).symm
  · rename_i h
    exact (ite_eq_right h).symm

include prep r₀' e

theorem recall_selected (h : Chosen nextLook.guide v.M i) :
    Answer nextLook.guide v.L v.order i j (recallAt x n r_b fₐ i.val) ∧
    (recallAt x n r_b fₐ i.val).2 ≠ 0 := by
  have u' := w.recall_at nextLook current i
  dsimp only at u'
  rw [u',ite_eq_left h]
  have p := current.finalState.state
  exact combine_old p (w.scan_closed prep.ranked prep.times nextLook.res current.exactScan).1
    e h r₀'.active r₀'.same (w.table_min prep.ranked prep.times nextLook current.exactScan
      p.writes.toCurrent i (logFactor n))

omit e in
theorem recall_larger (q : ¬Chosen nextLook.guide v.M i)
    (d₀ : r_b (v.M (w.afterHubs.ofAxis i)).pin.val < r_b i.val) :
    Answer nextLook.guide v.L v.order i j (recallAt x n r_b fₐ i.val) := by
  have h : ¬nextLook.res.full (w.afterHubs.ofAxis i) := fun t => q (.inl t)
  have p := current.finalState.state
  have l := w.passage_highest prep.ranked prep.times nextLook current.exactScan current.history h
  have u' := w.recall_at nextLook current i
  dsimp only at u'
  have y := w.probe_label prep.ranked prep.times nextLook current.exactScan p.writes.toCurrent
    j (logFactor n) r₀'.active
  have v' : (mapFor x n fₐ).2.1 j.val+2 = (Recall.tag nextLook.guide v.L v.order j).1 :=
    congrArg Prod.fst y
  rw [u',ite_eq_right q,ite_eq_left d₀,
    ← (w.narrow_leader prep.ranked prep.times nextLook current.exactScan r₀' h).1,v']
  exact combine_new (w.scan_closed prep.ranked prep.times nextLook.res current.exactScan).1
    (w.table_min prep.ranked prep.times nextLook current.exactScan p.writes.toCurrent i (logFactor n))
    (w.below_pin prep.ranked prep.times nextLook current.exactScan r₀' h l d₀)

end

/-! If an axis in a narrow group is skipped, the stored pin in that same group is passive, selected and has no lower priority. -/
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

include nextLook g s₀ whole

theorem narrow_chosen (r : nextLook.FirstIn (w.nextOrder nextLook v) i j)
    (e : ¬nextLook.res.full (w.afterHubs.ofAxis i)) :
    let y := (v.M (w.afterHubs.ofAxis i)).pin
    nextLook.parts.ofAxis i = nextLook.parts.ofAxis y ∧
    nextLook.guide.velocity y = 1 ∧ Chosen nextLook.guide v.M y := by
  let y := (v.M (w.afterHubs.ofAxis i)).pin
  have q := (w.scan_closed g s₀ nextLook.res whole).1
  have t := q.living nextLook.guide r.active
  rw [(w.narrow_leader g s₀ nextLook whole r e).1,childHub,w.afterHubs.own] at t
  have f := mt (q.large _) e
  have h : w.afterHubs.ofAxis y = w.afterHubs.ofAxis i := q.alone _ f
  have l : ¬nextLook.guide.active y := by
    change ¬(if nextLook.res.full (w.afterHubs.ofAxis y) then y ≠ nextLook.guide.point y
      else ¬nextLook.res.dark (w.afterHubs.ofAxis y) ∧ y = w.afterHubs.hub (w.afterHubs.ofAxis y))
    rw [h,ite_eq_right e]
    exact fun a => q.distinct _ t f a.2.symm
  have u : ¬nextLook.res.dark (w.afterHubs.ofAxis y) := by rw [h];exact q.bright _ t
  have d : nextLook.guide.velocity y = 1 :=
    (ite_eq_right l).trans (ite_eq_right u)
  have r' : nextLook.guide.point i = nextLook.guide.point y := congrArg nextLook.guide.pin h.symm
  exact ⟨nextLook.same_cluster.mpr r',d,.inr (congrArg (fun k => (v.M k).pin) h)⟩

end

/-! The physical memory records a correct earliest parent whenever it is nonempty at a part opening, and retains a largest contacted passive coordinate. -/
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
open Reserve.Recall

include prep nextLook current
theorem saved_parents :
    nextLook.Memorized (w.nextOrder nextLook v) r_b (savedParents x n r_b fₐ) := by
  constructor
  · intro i N p d e h
    obtain ⟨j,r,rfl⟩ := nextLook.first_in p d
    rw [saved_parent_at] at h ⊢
    refine w.answer_code prep.ranked prep.times nextLook current.exactScan r e ?_ h
    by_cases u : Chosen nextLook.guide v.M i
    · exact (w.recall_selected prep nextLook current r e u).1
    apply w.recall_larger prep nextLook current r u
    by_contra y
    have a := w.recall_at nextLook current i
    dsimp only at a
    rw [a,ite_eq_right u,ite_eq_right y] at h
    exact h rfl
  intro i N p d e t
  obtain ⟨j,r,rfl⟩ := nextLook.first_in p d
  by_cases u : Chosen nextLook.guide v.M i
  · exact ⟨i,rfl,e,le_rfl,by
      rw [saved_parent_at];exact (w.recall_selected prep nextLook current r e u).2⟩
  by_cases y : r_b (v.M (w.afterHubs.ofAxis i)).pin.val < r_b i.val
  · refine ⟨i,rfl,e,le_rfl,?_⟩
    rw [saved_parent_at]
    exact w.answer_exists prep.ranked prep.times nextLook current.exactScan r e
      (w.recall_larger prep nextLook current r u y) t
  obtain ⟨a,b,c⟩ := w.narrow_chosen prep.ranked prep.times nextLook current.exactScan r
    (fun f => u (.inl f))
  refine ⟨_,a,b,le_of_not_gt y,?_⟩
  rw [saved_parent_at]
  exact (w.recall_selected prep nextLook current (FirstIn.replace nextLook r a) b c).2

omit prep nextLook current in
theorem Memorized.transfer (h : w.Memorized ρ r_b r_d)
    (e : ∀ i j : Fin n, w.parts.ofAxis i = w.parts.ofAxis j →
      w.guide.velocity i = 1 → w.guide.velocity j = 1 →
      r_b i.val ≤ r_b j.val → r_e i.val ≤ r_e j.val) :
    w.Memorized ρ r_e r_d := by
  refine ⟨h.saved,?_⟩
  intro i N p d t k
  obtain ⟨j,l,r,s,f⟩ := h.largest i N p d t k
  exact ⟨j,l,r,e i j l t r s,f⟩

end

end Look

end NR53.Front
