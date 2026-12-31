import NR53.RefTime
import NR53.LadderVisitCost
import NR53.ReserveRankMap
import NR53.ReserveReport
import NR53.ReservePublishCost

/-! Relate both linear passes to the exact insertion set and the first used position of each new group. -/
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

variable {p₁' : Pane F} (book : Reserve.Current w.afterHubs p₁' v.L v.order)
include nextLook book

theorem need_at (h : nextLook.guide.active i) :
    otherUsed p₁' n i.val = true ↔ i ∈ nextLook.guide.needed v.L := by
  rw [otherUsed_eq]
  constructor
  · rintro ⟨j,l,e,d,a,b⟩
    let k : Fin n := ⟨j,l⟩
    have f := (book.book.flag k).mp e
    obtain ⟨y,r,t⟩ := book.book.matchV k f
    have u : y = i := Fin.ext (r.symm.trans b)
    subst y
    exact ⟨h,k,f,fun e => d (congrArg Fin.val e.symm),
      aux_appears t (fun e => d (congrArg Fin.val e.symm)) a⟩
  rintro ⟨_,j,e,d,h'⟩
  obtain ⟨y,r,t⟩ := book.book.matchV j e
  have u : y = i := by
    by_contra l
    exact h' (by simp [t,Skew.axis,Ne.symm d,Ne.symm l])
  subst y
  exact ⟨_,j.isLt,(book.book.flag j).mpr e,fun z => d (Fin.ext z.symm),
    fun a => h' (by simp [t,a,Skew.axis,Ne.symm d]),r⟩

omit nextLook in
theorem ref_at (f : v.L.used j) :
    Reserve.refers p₁' j.val i.val ↔ j = i ∨ v.L.v j i ≠ 0 := by
  obtain ⟨y,r,t⟩ := book.book.matchV j f
  constructor
  · rintro (a|⟨a,b⟩)
    · exact Or.inl (Fin.ext a)
    have u : y = i := Fin.ext (r.symm.trans b)
    subst y
    exact or_iff_not_imp_left.mpr fun d => aux_appears t d a
  rintro (rfl|z)
  · exact .inl rfl
  by_cases d : j = i
  · exact .inl (congrArg Fin.val d)
  have u : y = i := by
    by_contra a
    exact z (by simp [t,Skew.axis,Ne.symm d,Ne.symm a])
  subst y
  exact .inr ⟨fun a => z (by simp [t,a,Skew.axis,Ne.symm d]),r⟩

theorem minimum_at (s : Ledger nextLook.res (shade w.afterHubs v.M) v.L)
    (h : ∃ j, v.L.used j ∧ nextLook.guide.point j = nextLook.guide.point i ∧
      (j = i ∨ v.L.v j i ≠ 0))
    (q : ∀ j, v.L.used j → v.order j < n+2) (β : ℕ) :
    references (setup (hopBack x) n β) p₁' n i.val =
      nextLook.guide.startRank v.L v.order i := by
  let C := setup (hopBack x) n β
  let x₀ := references C p₁' n i.val
  let a := nextLook.guide.startRank v.L v.order i
  have h₀ : Set.Nonempty {k | ∃ j, v.L.used j ∧
      nextLook.guide.point j = nextLook.guide.point i ∧
      (j = i ∨ v.L.v j i ≠ 0) ∧ v.order j = k} := by
    obtain ⟨j,e,u,b⟩ := h
    exact ⟨_,j,e,u,b,rfl⟩
  obtain ⟨j,e,_,p,y⟩ : ∃ j, v.L.used j ∧ nextLook.guide.point j = nextLook.guide.point i ∧
      (j = i ∨ v.L.v j i ≠ 0) ∧ v.order j = a := Nat.sInf_mem h₀
  have u : a < C.2.2.1+2 := y ▸ q j e
  have a' : x₀ < a+1 := by
    refine (references_lt (c₀:=C) (k:=a+1) u).mpr
      ⟨_,j.isLt,(book.book.flag _).mpr e,?_,(w.ref_at book e).mpr p⟩
    rw [book.time j e,y];exact Nat.lt_succ_self _
  refine le_antisymm (Nat.le_of_lt_succ a') (le_of_not_gt fun g => ?_)
  obtain ⟨k,b,d,l',r⟩ := (references_lt (c₀:=C) (p:=p₁') (m:=n) (j:=i.val) u.le).mp g
  let y : Fin n := ⟨k,b⟩
  have f := (book.book.flag y).mp d
  have z := (w.ref_at (i:=i) book f).mp r
  have t : nextLook.guide.point y = nextLook.guide.point i :=
    z.elim (congrArg _) (nextLook.guide.same_point s f)
  exact l'.not_ge ((nextLook.guide.startRank_le f t z).trans_eq (book.time y f).symm)

end

/-! The physical keys implement the mathematical normalization exactly. Both the compacted and uncompacted positions are retained. -/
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

variable {p₁' : Pane F} (book : Reserve.Current w.afterHubs p₁' v.L v.order)
include g s₀ nextLook whole

theorem used_time (e : v.L.used j) : v.order j < n+2 :=
  ((w.scan_good g s₀ nextLook.res whole).1.fresh.2 _ e).trans_le
    (w.scan_stamps g s₀ whole).2

theorem some_in_group (h : nextLook.guide.active i) :
    ∃ j, v.L.used j ∧ nextLook.guide.point j = nextLook.guide.point i ∧
      (j = i ∨ v.L.v j i ≠ 0) := by
  have y := w.scan_sealed g s₀ nextLook whole
  obtain ⟨j,e,l⟩ := nextLook.guide.used_by y h
  exact ⟨j,e,nextLook.guide.same_point y.toLedger e l,.inr l⟩

theorem normalized_bound (i : Fin n) :
    nextLook.rekey (nextLook.guide.layout v.L v.order n Fin.val) i < rankBase n * rankBase n := by
  unfold rekey rankBase
  split
  next h =>
    obtain ⟨j,u,r,a⟩ := w.some_in_group g s₀ nextLook whole h
    have l := (nextLook.guide.startRank_le u r a).trans_lt (w.used_time g s₀ nextLook whole u)
    unfold Guide.layout revised
    split
    · unfold Guide.added
      nlinarith [i.isLt]
    split
    next e =>
      unfold Guide.prior
      have q := w.used_time g s₀ nextLook whole (j:=i) e
      nlinarith
    · positivity
  nlinarith [i.isLt]

include book

theorem key_at (β : ℕ) (i : Fin n) :
    (rankMap (setup (hopBack x) n β) p₁').2.1 i.val =
      nextLook.rekey (nextLook.guide.layout v.L v.order n Fin.val) i := by
  let c := setup (hopBack x) n β
  change tab 0 n (position c p₁' (references c p₁' n) (otherUsed p₁' n)) i.val = _
  rw [tab_in _ _ i.isLt,position,rekey]
  simp only [c,nextLook.setup_old]
  by_cases h : nextLook.guide.active i
  · rw [ite_eq_left h,ite_eq_left h,Guide.layout,revised]
    have q := w.need_at nextLook book h
    by_cases e : i ∈ nextLook.guide.needed v.L
    · rw [ite_eq_left (q.mpr e),ite_eq_left e]
      have m := w.minimum_at nextLook book (w.scan_sealed g s₀ nextLook whole).toLedger
        (w.some_in_group g s₀ nextLook whole h)
        (fun _ a => w.used_time g s₀ nextLook whole a) β
      change 2*((n+1)*references c p₁' n i.val+i.val) = _
      rw [show references c p₁' n _ = _ from m]
      rfl
    have u := (nextLook.guide.normalized_all (w.scan_sealed g s₀ nextLook whole) h).resolve_right e
    rw [ite_eq_right (mt q.mp e),ite_eq_right e,ite_eq_left u,book.time i u]
    rfl
  rw [ite_eq_right h,ite_eq_right h]

theorem rankMap_at (β : ℕ) (i : Fin n) :
    (rankMap (setup (hopBack x) n β) p₁').2.2.1 i.val = w.nextOrder nextLook v i :=
  ordinal_eq (m:=rankBase n) (by unfold rankBase; positivity) _
    (nextLook.rekey_inj (w.has_rank g s₀ nextLook whole).2)
    (w.key_at g s₀ nextLook whole book β) (w.normalized_bound g s₀ nextLook whole) i

end

/-! Read the next normalized order from its actual arrays. Rank compression and the construction of the insertion mask are both linear in the axis count. -/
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

def mapFor (x : Cabinet F) (n : ℕ) (f : Cursor F) :=
  rankMap (setup (hopBack x) n (logFactor n)) f.1.2.1.1.1.1

include prep nextLook current

theorem ranked_again :
    let h := w.nextOrder nextLook v
    let p := mapFor x n fₐ
    Function.Injective h ∧ Ranked nextLook.guide h ∧
    nextLook.Ranks h p.2.2.1 ∧ (∃ Z', nextLook.Timetable h Z') ∧
    (∀ i, nextLook.guide.active i → (p.1 i.val = true ↔ i ∈ nextLook.guide.needed v.L)) ∧
    (∀ i, p.2.1 i.val = nextLook.rekey (nextLook.guide.layout v.L v.order n Fin.val) i) := by
  have z := current.exactScan
  have e := current.finalState.state.writes.toCurrent
  have g := w.has_rank prep.ranked prep.times nextLook z
  have d := nextLook.indexed g.1 g.2
  exact ⟨d.1,d.2.2.1,fun i _ =>
    ⟨w.rankMap_at prep.ranked prep.times nextLook z e _ i,d.2.1 i⟩,d.2.2.2,
    fun _ a => w.need_at nextLook e a,w.key_at prep.ranked prep.times nextLook z e _⟩

end

/-! Recover the entire next contact map and normalized permutation from the charged scan. The equivalence holds for every resolution chosen in its proof. -/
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

def reveal (d : Data F) (k : ℕ) (f : Cursor F) : Reserve.Config F :=
  (Reserve.publish f.1.2.1.1 d k,d.1.2,d.1.1,k)

def revealRank (d : Data F) (k : ℕ) (f : Cursor F) :=
  let y := reveal d k f
  (y,rankMap y f.1.2.1.1.1.1)

include prep current

theorem revealed :
    reveal (litData (hopBack x).1.1) (logFactor n) fₐ =
      setup (hopBack x) n (logFactor n) := by
  obtain ⟨E₀,e⟩ := visible_resolution w.afterHubs
  have h := (w.scan_closed prep.ranked prep.times E₀ current.exactScan).1
  have l := w.next.root.lit
  rw [reveal,current.finalState.state.publish_eq h e l,l.length]
  rfl

theorem revealed_rank :
    revealRank (litData (hopBack x).1.1) (logFactor n) fₐ =
      (setup (hopBack x) n (logFactor n),mapFor x n fₐ) := by
  simp only [revealRank,w.revealed prep current,mapFor]

end

end Look

end NR53.Front
