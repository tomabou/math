import NR53.LadderDetour
import NR53.LadderDetourCost
import NR53.LadderPairRow

/-! Except at paid displacements an old primary crosses the output boundary exactly at its own rank. -/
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
variable {l₀ : ℕ}
include g s₀ nextLook whole

omit whole in
theorem in_rank (s : w.Stops ρ Z N zₐ' b')
    (a₀ : w.guide.active i) (h : zₐ'.L.used i) : ρ i < N := by
  have m := (w.state_at g s₀ nextLook.res s).1
  refine (w.eligible_in s₀ ?_).2 a₀
  exact by_contra fun e => one_ne_zero ((m.frame.sparse.lead h).symm.trans (m.zone.inside _ h _ e))

theorem rank_cut (d₀ : ¬w.detour nextLook v.L i) (a₀ : w.guide.active i)
    (s : w.Stops ρ Z N zₐ' b')
    (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld zₐ' v t') :
    zₐ'.L.used i ↔ ρ i < N :=
  ⟨w.in_rank g s₀ nextLook s a₀,fun h => w.by_rank g s₀ nextLook whole d₀ a₀ h s q⟩

theorem rank_written (d₀ : ¬w.detour nextLook v.L i) (a₀ : w.guide.active i) :
    v.L.used i :=
  (whole.rest.kept (w.by_rank g s₀ nextLook whole d₀ a₀ (whole.last i a₀)
    whole.stops whole.rest)).1

theorem rank_stamp (d₀ : ¬w.detour nextLook v.L i) (a₀ : w.guide.active i)
    (s : w.Stops ρ Z N zₐ' b')
    (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld zₐ' v t') :
    v.order i < zₐ'.next ↔ ρ i < N := by
  rw [← w.rank_cut g s₀ nextLook whole d₀ a₀ s q]
  have z := (w.state_at g s₀ nextLook.res s).1.fresh
  exact ⟨fun e => (q.chronology.2 i (w.rank_written g s₀ nextLook whole d₀ a₀) e).1,
    fun h => (q.kept h).2.2.trans_lt (z.2 i h)⟩

end

/-! The order of every pair retained outside the displacement set is unchanged by the scan and normalization. -/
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
variable {l₀ : ℕ}
include g s₀ nextLook whole

theorem rank_compare (d₀ : ¬w.detour nextLook v.L i) (a₀ : w.guide.active i)
    (b₀ : w.guide.active j) (e : ρ i < ρ j) : v.order i < v.order j ∨ ¬v.L.used j := by
  obtain ⟨z,k,q,s,h,_⟩ := whole.stops.earlier (m:=ρ i+1) (whole.last i a₀)
  have y := h.trans whole.rest
  have f := (w.rank_stamp g s₀ nextLook whole d₀ a₀ s y).mpr (Nat.lt_succ_self _)
  exact or_iff_not_imp_right.mpr fun p => lt_of_not_ge fun r => e.not_ge
    (Nat.le_of_lt_succ (w.in_rank g s₀ nextLook s b₀
      (y.chronology.2 j (not_not.mp p) (r.trans_lt f)).1))

theorem rank_kept (d₀ : ¬w.detour nextLook v.L i) (a₀ : nextLook.guide.active i) :
    w.guide.active i ∧ v.L.used i ∧ i ∉ nextLook.guide.needed v.L := by
  have a : i ∉ nextLook.guide.needed v.L := fun h =>
    d₀ (.inr (.inl (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have b := (nextLook.guide.normalized_all (w.scan_sealed g s₀ nextLook whole) a₀).resolve_right a
  exact ⟨by_contra fun t => d₀ (.inl (mem_filter.mpr ⟨mem_univ _,b,t⟩)),b,a⟩

theorem rank_stable (d₀ : ¬w.detour nextLook v.L i) (d₁ : ¬w.detour nextLook v.L j)
    (a₀ : nextLook.guide.active i) (a₁ : nextLook.guide.active j)
    (e : ρ i < ρ j) : w.nextOrder nextLook v i < w.nextOrder nextLook v j := by
  obtain ⟨r,_,m⟩ := w.rank_kept g s₀ nextLook whole d₀ a₀
  obtain ⟨s,h,z⟩ := w.rank_kept g s₀ nextLook whole d₁ a₁
  have y := (w.rank_compare g s₀ nextLook whole d₀ r s e).resolve_right (not_not.mpr h)
  exact lt_of_not_ge fun t =>
    y.not_ge (w.order_preserved g s₀ nextLook whole a₀ a₁ m z t).2.2

theorem rank_reflect (f : Function.Injective ρ)
    (d₀ : ¬w.detour nextLook v.L i) (d₁ : ¬w.detour nextLook v.L j)
    (a₀ : nextLook.guide.active i) (a₁ : nextLook.guide.active j) :
    w.nextOrder nextLook v i < w.nextOrder nextLook v j ↔ ρ i < ρ j := by
  refine ⟨fun h => ?_,w.rank_stable g s₀ nextLook whole d₀ d₁ a₀ a₁⟩
  rcases lt_trichotomy (ρ i) (ρ j) with y|y|y
  · exact y
  · exact (h.ne (congrArg _ (f y))).elim
  exact (h.not_ge (w.rank_stable g s₀ nextLook whole d₁ d₀ a₁ a₀ y).le).elim

end

/-! Common coordinates in the old order, the chronological log, and the normalized order. -/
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
variable {l₀ : ℕ}
include g s₀ nextLook whole

def ranksIn := univ.filter w.guide.active
def writtenSet (A : Posted F (Fin n)) := univ.filter A.used
def retained (A : Posted F (Fin n)) :=
  nextLook.ranksIn.filter (fun i => ¬w.detour nextLook A i)

theorem retained_sub :
    w.retained nextLook v.L ⊆ w.ranksIn ∧
    w.retained nextLook v.L ⊆ writtenSet v.L ∧
    w.retained nextLook v.L ⊆ nextLook.ranksIn := by
  have h (i : Fin n) (a : i ∈ w.retained nextLook v.L) :=
    w.rank_kept g s₀ nextLook whole (mem_filter.mp a).2 (mem_filter.mp (mem_filter.mp a).1).2
  exact ⟨fun i a => mem_filter.mpr ⟨mem_univ _,(h i a).1⟩,
    fun i a => mem_filter.mpr ⟨mem_univ _,(h i a).2.1⟩,filter_subset ..⟩

end

/-! Potential for weighted edits to the three ordered lists. It includes deletions at normalization and insertions during the scan. -/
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
variable {l₀ : ℕ}
include g s₀ nextLook whole

def rankFund :=
  2*fanWork x.1.1.1.1.1.2 w.ranksIn + 4*w.coolCost

def rankToll (A : Posted F (Fin n)) :=
  let K := w.retained nextLook A
  fanWork x.1.1.1.1.1.2 (w.ranksIn \ K) +
  fanWork x.1.1.1.1.1.2 (writtenSet A \ K) +
  fanWork x.1.1.1.1.1.2 (nextLook.ranksIn \ K)

omit g s₀ nextLook whole in
theorem rank_fund_le :
    w.rankFund ≤ 12*(x.1.1.1.1.1.2+1)*(n+1) := by
  have a := w.all_fans
  have h : fanWork x.1.1.1.1.1.2 w.ranksIn ≤ fanWork x.1.1.1.1.1.2 (univ : Finset (Fin n)) :=
    sum_le_sum_of_subset (subset_univ _)
  have u : w.coolCost ≤ fanWork x.1.1.1.1.1.2 (univ : Finset (Fin n)) :=
    by unfold coolCost fanWork; exact sum_le_sum_of_subset (filter_subset ..)
  unfold rankFund
  nlinarith

theorem detour_fund :
    fanWork x.1.1.1.1.1.2 (univ.filter (w.detour nextLook v.L)) + nextLook.coolCost ≤
      6*ratePairs n x + w.coolCost := by
  have l := w.fan_detour nextLook v.L
  have r := w.scan_payment g s₀ nextLook whole
  have u : fanWork x.1.1.1.1.1.2 (univ.filter (w.expands nextLook)) + nextLook.coolCost =
      w.coolCost := w.hot_payment nextLook univ
  omega

omit w g s₀ nextLook whole in
theorem fan_sdiff (h : J ⊆ K) (m : ℕ) :
    fanWork m (K \ J) + fanWork m J = fanWork m K :=
  sum_sdiff h

omit w g s₀ nextLook whole in
theorem fan_lower (m : ℕ) (h : m ≤ n) (K : Finset (Fin n)) :
    #K*(m+1) ≤ fanWork m K := by
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [Reserve.count]
  split <;> omega

end

/-! The unchanged subsequence may be shared. Deleting and inserting all the remaining entries costs a telescoping weighted sum. -/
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
variable {l₀ : ℕ}
include g s₀ nextLook whole

theorem rank_debit :
    w.rankToll nextLook v.L + nextLook.rankFund ≤ 24*ratePairs n x + w.rankFund := by
  let m := x.1.1.1.1.1.2
  let G := w.retained nextLook v.L
  let B := univ.filter (w.detour nextLook v.L)
  obtain ⟨A,C,D⟩ := w.retained_sub g s₀ nextLook whole
  have l : writtenSet v.L ⊆ w.ranksIn ∪ B := by
    intro i y
    by_cases h : w.guide.active i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      .inl (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp y).2,h⟩)⟩)
  have y : nextLook.ranksIn \ G ⊆ B := by
    intro i e
    obtain ⟨h,d⟩ := mem_sdiff.mp e
    exact mem_filter.mpr ⟨mem_univ _,by_contra fun q => d (mem_filter.mpr ⟨h,q⟩)⟩
  have a : fanWork m (writtenSet v.L) ≤ fanWork m w.ranksIn + fanWork m B :=
    (sum_le_sum_of_subset l).trans (fan_union ..)
  have b : fanWork m (nextLook.ranksIn \ G) ≤ fanWork m B :=
    sum_le_sum_of_subset y
  have s := fan_sdiff A m
  have t := fan_sdiff C m
  have z := fan_sdiff D m
  have v₀ := w.detour_fund g s₀ nextLook whole
  have e₀ : (hopBack x).1.1.1.1.1.2 = m := rfl
  simp only [rankToll,rankFund,e₀]
  dsimp [G,m,B] at *
  omega

def rankEdits (A : Posted F (Fin n)) :=
  let K := w.retained nextLook A
  #(w.ranksIn \ K) + #(writtenSet A \ K) + #(nextLook.ranksIn \ K)

omit g s₀ whole in
theorem edits_debit (A : Posted F (Fin n)) :
    w.rankEdits nextLook A * (x.1.1.1.1.1.2+1) ≤ w.rankToll nextLook A := by
  have y := fan_lower x.1.1.1.1.1.2 w.state.root.data.bound
  simp only [rankEdits,rankToll,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (y _) (y _)) (y _)

end

end Look

end NR53.Front
