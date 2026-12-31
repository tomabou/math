import NR53.LadderRankMachine
import NR53.LadderRenew
import NR53.ActivityProjection

/-! A closing rank can be represented by a different primary. Such displacements are charged to a trial or to the transition of a same-side coordinate to a full group. -/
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

def expands (i : Fin n) :=
  w.guide.stage.level i ≠ 2 ∧ nextLook.guide.stage.level i = 2

def detour (A : Posted F (Fin n)) (i : Fin n) :=
  i ∈ w.trials A ∨ i ∈ w.insertions nextLook A ∨
    ∃ l, w.guide.stage.pin l = i ∧ w.dye i = w.dye l ∧
      (l ∈ w.trials A ∨ w.expands nextLook l)

theorem low_active (e : w.guide.active i) (q : w.guide.stage.level i ≠ 2) :
    w.guide.stage.level i = 1 ∧ w.guide.stage.pin i = i :=
  ((w.guide.falling i).mpr e).resolve_left (fun f => q f.1)

theorem same_source (l : w.guide.stage.pin i = i) (u : w.project y i ≠ 0) :
    ∃ j, w.guide.stage.pin j = i ∧ w.dye i = w.dye j ∧ y j ≠ 0 := by
  change (if w.guide.active i then (w.peel.tight w.mid).lift y i else 0) ≠ 0 at u
  split at u
  · obtain ⟨j,h,_,e,t⟩ := Activity.source (i:=i) (z:=y) w.peel.shear l u
    refine ⟨j,h,?_,t⟩
    change (if w.dye i then (1:ℤ) else -1) = (if w.dye j then 1 else -1) at e
    cases a : w.dye i <;> cases b : w.dye j <;> simp_all only [↓reduceIte,Bool.false_eq_true] <;> omega
  exact (u rfl).elim

include nextLook g s₀ whole

theorem at_primary (e : v.L.used j) (d : v.L.v j i ≠ 0)
    (l : nextLook.guide.stage.level i ≠ 2) : j = i := by
  have q := (w.scan_closed g s₀ nextLook.res whole).1
  have h : ¬(v.M (w.afterHubs.ofAxis j)).wide := by
    rw [← q.inner _ e _ d]
    exact fun h => l ((nextLook.guide.hot _).mpr (q.large _ h))
  rw [q.narrow j e h] at d
  exact by_contra fun r => d (by simp [Skew.axis,Ne.symm r])

theorem other_primary (h : w.guide.active i) (e : v.L.used j) (p : w.project (v.L.v j) i ≠ 0)
    (r : j ≠ i) : w.detour nextLook v.L i := by
  by_cases l : w.guide.stage.level i = 2
  · rw [w.former h (w.closed i l)] at p
    exact ((w.scan_closed g s₀ nextLook.res whole).2.1 _ e i (Ne.symm r) p ⟨l,h⟩).elim
  obtain ⟨k,b,u,s⟩ := w.same_source (w.low_active h l).2 p
  have z : w.guide.stage.level k ≠ 2 := by rwa [← w.guide.stage.common k,b]
  refine Or.inr (Or.inr ⟨k,b,u,?_⟩)
  by_cases a : nextLook.guide.stage.level k = 2
  · exact Or.inr ⟨z,a⟩
  have m := w.at_primary g s₀ nextLook whole e s a
  subst k
  exact Or.inl (mem_filter.mpr ⟨mem_univ _,e,fun a =>
    r ((w.low_active a z).2.symm.trans b)⟩)

end

/-! The potential counts opposite-side pairs in which a narrow part has already been admitted by the time of a particular active coordinate. It includes the pivot itself. -/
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

def held (ρ : Fin n → ℕ) (i j : Fin n) : Prop :=
  w.dye j = !w.dye i ∧ w.guide.active i ∧ w.guide.stage.level j ≠ 2 ∧
    ∃ l, w.guide.active l ∧ w.parts.ofAxis l = w.parts.ofAxis j ∧ ρ l ≤ ρ i

def nextOrder (v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  compact (nextLook.rekey (nextLook.guide.layout v.L v.order n Fin.val))

def childHub (j : Fin n) := w.afterHubs.hub (w.afterHubs.ofAxis j)

theorem cold_slot (h : nextLook.guide.stage.level j ≠ 2)
    (p : nextLook.parts.ofAxis l = nextLook.parts.ofAxis j) (b : nextLook.guide.active l) :
    l = w.childHub j ∧ nextLook.guide.stage.level l ≠ 2 := by
  have z : nextLook.guide.stage.pin l = nextLook.guide.stage.pin j := congrArg Subtype.val p
  have m : nextLook.guide.stage.level l ≠ 2 := by
    rwa [← nextLook.guide.stage.common l,z,nextLook.guide.stage.common]
  exact ⟨(nextLook.low_active b m).2.symm.trans (z.trans (w.cold_child nextLook h)),m⟩

theorem held_of_active (h : w.guide.active i) (e : w.dye j = !w.dye i)
    (g : w.guide.stage.level j ≠ 2) (q : j ∈ w.eligible ρ Z (ρ i+1)) :
    w.held ρ i j := by
  obtain ⟨l,a,f,s⟩ := q.1
  exact ⟨e,h,g,l,a,s,Nat.le_of_lt_succ f⟩

include g s₀ nextLook whole

theorem order_preserved (h : nextLook.guide.active i) (a : nextLook.guide.active j)
    (c : i ∉ nextLook.guide.needed v.L) (r : j ∉ nextLook.guide.needed v.L)
    (d : w.nextOrder nextLook v j ≤ w.nextOrder nextLook v i) :
    v.L.used i ∧ v.L.used j ∧ v.order j ≤ v.order i := by
  have m := w.scan_sealed g s₀ nextLook whole
  have u : v.L.used i := (nextLook.guide.normalized_all m h).resolve_right c
  have z : v.L.used j := (nextLook.guide.normalized_all m a).resolve_right r
  refine ⟨u,z,le_of_not_gt fun q => d.not_gt ?_⟩
  apply (w.renew g s₀ nextLook whole).2.2.2.1 _ _ h a
  have b : i ∈ primary v.L := u
  have e : j ∈ primary v.L := z
  simp only [Guide.layout,revised,ite_eq_right c,ite_eq_right r,
    ite_eq_left b,ite_eq_left e,Guide.prior]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left q (Nat.succ_pos n)) _

theorem held_child (d : ¬w.detour nextLook v.L i)
    (a : nextLook.held (w.nextOrder nextLook v) i j) :
    w.dye j = !w.dye i ∧ w.guide.stage.level j ≠ 2 ∧ w.guide.active i ∧ v.L.used i ∧
      v.L.used (w.childHub j) ∧ v.order (w.childHub j) ≤ v.order i := by
  obtain ⟨y,h,f,l,r,e,z⟩ := a
  obtain ⟨p,b⟩ := w.cold_slot nextLook f e r
  have q : i ∉ nextLook.guide.needed v.L := fun t =>
    d (.inr (.inl (mem_filter.mpr ⟨mem_univ _,t⟩)))
  have m : l ∉ nextLook.guide.needed v.L := fun t =>
    b ((nextLook.guide.hot _).mpr (nextLook.guide.needed_full
      (w.scan_sealed g s₀ nextLook whole).toLedger t))
  obtain ⟨s,u,c⟩ := w.order_preserved g s₀ nextLook whole h r q m z
  subst l
  exact ⟨y,mt (w.grows nextLook j) f,by_contra (fun t =>
    d (.inl (mem_filter.mpr ⟨mem_univ _,s,t⟩))),s,u,c⟩

end

/-! Outside the charged displacements each old active coordinate occurs in its own closed prefix. The potential of a pair can only decrease. -/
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

theorem earlier_used (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld zₐ' v t')
    (f : Fresh zₐ'.L zₐ'.order zₐ'.next)
    (e : zₐ'.L.used i) (r : v.L.used j) (h : v.order j ≤ v.order i) :
    zₐ'.L.used j :=
  (q.chronology.2 j r (h.trans_lt ((q.kept e).2.2.trans_lt (f.2 i e)))).1

include g s₀ nextLook whole

theorem by_rank (d₀ : ¬w.detour nextLook v.L i) (a₀ : w.guide.active i)
    (l : ρ i < N) (s : w.Stops ρ Z N zₐ' b')
    (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld zₐ' v t') : zₐ'.L.used i := by
  have g₀ := (w.state_at g s₀ nextLook.res s).1
  obtain ⟨j,h,p⟩ := (w.cut_window s₀ g₀ s.done).represents a₀ l
  by_cases e : j = i
  · rwa [← e]
  obtain ⟨y,z,_⟩ := q.kept h
  exact (d₀ (w.other_primary g s₀ nextLook whole a₀ y (by rwa [z]) e)).elim

theorem held_mono (d₀ : ¬w.detour nextLook v.L i)
    (a₀ : nextLook.held (w.nextOrder nextLook v) i j) : w.held ρ i j := by
  obtain ⟨h,c,r,_,e,l⟩ := w.held_child g s₀ nextLook whole d₀ a₀
  obtain ⟨z,k,q,b,m,_⟩ := whole.stops.earlier (m:=ρ i+1) (whole.last i r)
  have y := m.trans whole.rest
  have u := w.by_rank g s₀ nextLook whole d₀ r (Nat.lt_succ_self _) b y
  have a := (w.state_at g s₀ nextLook.res b).1
  have k := w.earlier_used y a.fresh u e l
  have t : (z.M (w.afterHubs.ofAxis j)).live := by
    have f := (a.frame.permits _ k).1
    rwa [childHub,w.afterHubs.own] at f
  obtain ⟨j',p,v,f⟩ := (a.zone.hub _ t).1
  exact ⟨h,r,c,j',p,f.trans (w.hub_part j),Nat.le_of_lt_succ v⟩

end

/-! Each recorded examination witnesses both the closed prefix and a later moment when the opposite child is still dormant. The latter rules out the corresponding new inversion. -/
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

def tested (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (i j : Fin n) :=
  ∃ N b t l u z, N ≤ n ∧ w.Stops ρ Z N u b ∧
    Delayed.Chain w.afterHubs (w.nextSet ρ Z N) w.fixedOld u z t ∧
    Delayed.Chain w.afterHubs Set.univ w.fixedOld z v l ∧ ¬u.L.used i ∧ z.L.used i ∧
    j ∈ sleeping w.afterHubs (w.lateSet (w.nextSet ρ Z N) (!w.dye i)) z

theorem remains_alive (d₀ : Delayed.Chain w.afterHubs L w.fixedOld zₐ' z_b' t')
    (h : Delayed.Good V L w.fixedOld zₐ')
    (e : (zₐ'.M (w.afterHubs.ofAxis j)).live) :
    (z_b'.M (w.afterHubs.ofAxis j)).live := by
  induction d₀ with
  | nil => exact e
  | step p l ih => exact (p.good h).live l _ ih

include g s₀ nextLook whole

theorem bin_good (h : N ≤ n) (e : w.Stops ρ Z N zₐ' b') :
    Delayed.Good nextLook.res (w.nextSet ρ Z N) w.fixedOld zₐ' := by
  rcases h.eq_or_lt with rfl|h
  · rw [nextSet,ite_eq_right (lt_irrefl _)]
    exact w.unrestricted g s₀ nextLook.res e whole.last
  rw [nextSet,ite_eq_left h]
  exact w.lift_cut g s₀ (w.state_at g s₀ nextLook.res e).1 e.done

theorem test_uses (m : Function.Injective ρ) (d₀ : ¬w.detour nextLook v.L i)
    (h : w.tested ρ Z v i j) :
    w.held ρ i j ∧ ¬nextLook.held (w.nextOrder nextLook v) i j := by
  obtain ⟨N,b',l,r,u',z,u₀,e,h,t,f,a,c⟩ := h
  obtain ⟨⟨k,_,y⟩,s⟩ := (mem_filter.mp c).2
  have q := w.bin_good g s₀ nextLook whole u₀ e
  have d := h.good q
  have i₀ : w.guide.active i := by_contra (fun g =>
    d₀ (.inl (mem_filter.mpr ⟨mem_univ _,(t.kept a).1,g⟩)))
  have n₀ : N ≤ ρ i := le_of_not_gt (fun b =>
    f (w.by_rank g s₀ nextLook whole d₀ i₀ b e ((h.mono (Set.subset_univ _)).trans t)))
  have k₀ : N < n := n₀.trans_lt (whole.last _ i₀)
  rw [nextSet,ite_eq_left k₀] at k
  constructor
  · apply w.held_of_active i₀ y _ (w.eligible_grow (Nat.succ_le_succ n₀) k)
    intro p
    have g₀ := (w.state_at g s₀ nextLook.res e).1
    have b := w.before_dead g₀.frame (w.cut_window s₀ g₀ e.done) (w.closed j p)
      (fun l => s (w.remains_alive h q l))
    obtain ⟨j',v',l',x'⟩ := k.1
    have l₀ : ρ j' = N := by
      have l₁ : ¬ρ j' < N := fun c => b ⟨j',v',c,x'⟩
      omega
    have r₀ : ρ i < N+1 := by
      have h : i ∈ w.nextSet ρ Z N := by
        by_contra e
        exact one_ne_zero ((d.frame.sparse.lead a).symm.trans (d.zone.inside _ a _ e))
      rw [nextSet,ite_eq_left k₀] at h
      exact h.2 i₀
    have p' : i = j' := m (by omega)
    subst j'
    have z' := (d.frame.permits _ a).1
    rw [w.same_child (w.closed j p) x'] at z'
    exact s z'
  · intro r'
    obtain ⟨_,_,_,_,u',b⟩ := w.held_child g s₀ nextLook whole d₀ r'
    have r := (d.frame.permits _ (w.earlier_used t d.fresh a u' b)).1
    rw [childHub,w.afterHubs.own] at r
    exact s r

end

end Look

end NR53.Front
