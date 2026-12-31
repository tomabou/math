import NR53.LadderDetour
import NR53.DelayedChronology
import NR53.LadderOpeningRank
import NR53.RecallMerge
import NR53.LadderNarrowAccess
import NR53.LadderPairCount

/-! When one narrow hub is the only allowed unposted direction, it must be the very next post, even if the queue first discards stale work. -/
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

variable {k₀ : w.peel.Tops}

theorem Process.only_one (h : w.Process L r_b u v t a)
    (q : Delayed.Good V L w.fixedOld u)
    (e : ¬V.full k₀) (p : (u.M k₀).live) (l : w.afterHubs.hub k₀ ∈ L)
    (y : ¬u.L.used (w.afterHubs.hub k₀))
    (d : ∀ i ∈ L, w.afterHubs.permits u.M i → ¬u.L.used i → i = w.afterHubs.hub k₀) :
    v.L.used (w.afterHubs.hub k₀) ∧
    ∀ i, PriorHit w.afterData v (w.afterHubs.hub k₀) i → Heard w.afterData u.L u.order i := by
  induction h with
  | stop h => exact (y (h.1 _ l (q.hub_available e p))).elim
  | @step u v z s a b c m g ih =>
    cases m with
    | skip => exact ih q p y d
    | ring r => exact (y (r _ l (q.hub_available e p))).elim
    | @issue _ _ i h r j t =>
      rcases h.only_hub q e d (fun k => (t k).mp) with u₀|rfl
      · have f := ((j _).mp u₀).resolve_right y
        subst i
        have k := Process.chain w g
        exact ⟨(k.kept u₀).1,fun _ b =>
          h.was_heard j (k.old_hit (h.good q).fresh u₀ b)⟩
      exact (r ((j _).mpr (.inl rfl))).elim

theorem Process.woke (h : w.Process L r_b (u.wakeAt w.afterHubs j t z) v t' a)
    (q : Delayed.Good V L w.fixedOld u) (e : ¬V.full (w.afterHubs.ofAxis j))
    (d : w.Entry L u j t z) (r : w.quietPosts L u) :
    v.L.used (w.childHub j) ∧
      (v.M (w.afterHubs.ofAxis j)).pin = j ∧
      ∀ i, PriorHit w.afterData v (w.childHub j) i → Heard w.afterData u.L u.order i := by
  obtain ⟨l,a,b,c⟩ := d
  have m : Delayed.Move w.afterHubs L w.fixedOld u (u.wakeAt w.afterHubs j t z) :=
    .wake l a b c
  have p : ((u.wakeAt w.afterHubs j t z).M (w.afterHubs.ofAxis j)).live := by
    simp only [Delayed.Desk.wakeAt,wake_here]
    exact q.frame.pos c.issued
  have y : ¬u.L.used (w.childHub j) := fun u₀ => b (by
    have x := (q.frame.permits _ u₀).1
    rwa [childHub,w.afterHubs.own] at x)
  have k := q.follow m
  have f := Process.only_one w h k e p (q.hubs j l) y (q.just_awake r b c e)
  refine ⟨f.1,?_,f.2⟩
  rw [(Process.chain w h).stable k e p,Delayed.Desk.wakeAt]
  simp only [wake_here]

end

/-! A narrow part's recorded pin dominates every contact before its hub. The invariant is propagated across every queue interaction. -/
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

def HighestPast (v : Delayed.Desk F w.peel.Tops (Fin n)) (p : Mem ℕ) (i : Fin n) :=
  (v.M (w.afterHubs.ofAxis i)).live →
    v.L.used (w.childHub i) ∧
      (PriorHit w.afterData v (w.childHub i) i →
        p i.val ≤ p (v.M (w.afterHubs.ofAxis i)).pin.val)

theorem HighestPast.stay (m : w.HighestPast u r_b i)
    (q : Delayed.Good V L w.fixedOld u) (e : ¬V.full (w.afterHubs.ofAxis i))
    (p : Delayed.Chain w.afterHubs L w.fixedOld u v t)
    (d : (v.M (w.afterHubs.ofAxis i)).live → (u.M (w.afterHubs.ofAxis i)).live) :
    w.HighestPast v r_b i := by
  intro l
  have z := m (d l)
  rw [p.stable q e (d l)]
  exact ⟨(p.kept z.1).1,fun h => z.2 (p.old_hit q.fresh z.1 h)⟩

theorem Process.highest (h : w.Process L r_b u v t a) (q : Delayed.Good V L w.fixedOld u)
    (e : ¬V.full (w.afterHubs.ofAxis i))
    (f : ∀ j ∈ L, w.afterHubs.ofAxis i = w.afterHubs.ofAxis j → i ∈ L ∧ ¬w.fixedOld i)
    (p : w.HighestPast u r_b i) :
    w.HighestPast v r_b i := by
  induction h with
  | stop => exact p
  | @step u v z s a b c m h ih =>
    have l := Interaction.chain w m
    have d := l.good q
    cases m with
    | skip => exact ih d p
    | issue _ _ _ t =>
      exact ih d (HighestPast.stay w p q e l (t _).mp)
    | ring r m =>
      cases m with
      | skip => exact ih d p
      | @take j t y k b =>
        by_cases v : w.afterHubs.ofAxis i = w.afterHubs.ofAxis j
        · have z₀ := Process.woke w h q (v ▸ e) k r
          have z₁ := f j k.1 v
          intro _
          rw [childHub,v,z₀.2.1]
          exact ⟨z₀.1,fun t => b _ z₁.1 z₁.2 v (z₀.2.2 _ t)⟩
        apply ih d
        apply HighestPast.stay w p q e l
        simp only [Delayed.Desk.wakeAt,wake_away v,imp_self]

end

/-! Comparing two active keys is equivalent to comparing the compact ranks. This converts between a stored label and a nonzero entry strictly before a part. -/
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

include g s₀ nextLook whole

theorem key_before (e : nextLook.guide.active i) (d : nextLook.guide.active j) :
    (Recall.tag nextLook.guide v.L v.order i).1 < (Recall.tag nextLook.guide v.L v.order j).1 ↔
      w.nextOrder nextLook v i < w.nextOrder nextLook v j := by
  simp only [Recall.tag,Recall.slot,Nat.add_lt_add_iff_right,
    Nat.mul_lt_mul_left (by decide : 0 < 2)]
  have h := (w.renew g s₀ nextLook whole).2.2.2.1
  refine ⟨h _ _ e d,fun t => lt_of_not_ge fun b => ?_⟩
  rcases b.eq_or_lt with y|y
  · exact t.ne (congrArg (w.nextOrder nextLook v)
      ((w.has_rank g s₀ nextLook whole).2 d e y).symm)
  exact t.not_ge (h _ _ d e y).le

omit g s₀ whole in
theorem before_strike (r : nextLook.FirstIn (w.nextOrder nextLook v) i j)
    (e : nextLook.guide.velocity i = 1) (d : nextLook.guide.active l)
    (t : w.nextOrder nextLook v l < w.nextOrder nextLook v j) :
    (w.afterData.B *ᵥ nextLook.guide.vec l) i ≠ 0 ↔ nextLook.previous l i ≠ 0 := by
  rw [nextLook.entry_contact r e d t,neg_ne_zero];rfl

theorem prior_hits (r : nextLook.FirstIn (w.nextOrder nextLook v) i j)
    (e : nextLook.guide.velocity i = 1) :
    nextLook.formerHit (w.nextOrder nextLook v) (w.nextOrder nextLook v j) i ↔
    ∃ y, Hits nextLook.guide v.L v.order i y ∧
      y.1 < (Recall.tag nextLook.guide v.L v.order j).1 := by
  rw [formerHit,nextLook.input_contact e]
  constructor
  · rintro (h|⟨l,d,t,q⟩)
    · exact ⟨_,.inl ⟨h,rfl⟩,by simp [Recall.origin,Recall.tag,Recall.slot]⟩
    exact ⟨_,.inr ⟨l,⟨d,(w.before_strike nextLook r e d t).mpr q⟩,rfl⟩,
      (w.key_before g s₀ nextLook whole d r.active).mpr t⟩
  rintro ⟨y,⟨h,rfl⟩|⟨l,⟨d,q⟩,rfl⟩,t⟩
  · exact .inl h
  have z := (w.key_before g s₀ nextLook whole d r.active).mp t
  exact .inr ⟨l,d,z,(w.before_strike nextLook r e d z).mp q⟩

end

/-! A prefix minimum provides the exact old parent code, including the distinct source code. A zero code certifies absence on that prefix. -/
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

include g s₀ nextLook whole
variable (r₀' : nextLook.FirstIn (w.nextOrder nextLook v) i j)
  (e : nextLook.guide.velocity i = 1)
  (d₀ : Answer nextLook.guide v.L v.order i j lb)
include r₀' e d₀

theorem answer_code (h : lb.2 ≠ 0) :
    nextLook.ParentCode (w.nextOrder nextLook v) (w.nextOrder nextLook v j) i lb.2 := by
  rcases d₀ with ⟨rfl,_⟩|⟨⟨z,l⟩,_,m⟩
  · exact (h rfl).elim
  rw [ParentCode,nextLook.input_contact e]
  rcases z with ⟨q,rfl⟩|⟨l',⟨a,r⟩,rfl⟩
  · exact .inl ⟨rfl,q⟩
  have t₀ := (w.key_before g s₀ nextLook whole a r₀'.active).mp l
  refine .inr ⟨?_,l',a,t₀,rfl,(w.before_strike nextLook r₀' e a t₀).mp r,?_⟩
  · by_contra b
    have y := m Recall.origin ⟨.inl ⟨b,rfl⟩,by simp [Recall.origin,Recall.tag,Recall.slot]⟩
    simp [Recall.origin,Recall.tag,Recall.slot] at y
  intro l₀ d t
  have h₀ := (w.key_before g s₀ nextLook whole d a).mpr t
  by_contra b
  have z := (w.before_strike nextLook r₀' e d (t.trans t₀)).mpr b
  exact h₀.not_ge (m _ ⟨.inr ⟨l₀,⟨d,z⟩,rfl⟩,h₀.trans l⟩)

theorem answer_exists (h : nextLook.formerHit (w.nextOrder nextLook v)
    (w.nextOrder nextLook v j) i) : lb.2 ≠ 0 := by
  obtain ⟨y,q⟩ := (w.prior_hits g s₀ nextLook whole r₀' e).mp h
  have d := (MinOf.of_hit d₀ (v:=y) q).1.1
  rcases d with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> exact Nat.succ_ne_zero _

end

/-! At the final rank the original narrow pin is a maximum for all original contacts preceding its single active hub. -/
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

theorem passage_highest (hist : w.Passage d β ρ Z V rₐ r_b jₐ N zₐ' fₐ b' t' a')
    (e : ¬nextLook.res.full (w.afterHubs.ofAxis i)) :
    w.HighestPast zₐ' r_b i := by
  induction hist with
  | init => exact fun l => (Nat.lt_irrefl 0 l).elim
  | @next N b k t l a m u v' z z' h p r ih =>
    have q := w.bin_good g s₀ nextLook whole h (Passage.stopped w p h)
    exact Process.highest w r.history q e (w.narrow_access nextLook e) ih

variable (r₀' : nextLook.FirstIn (w.nextOrder nextLook v) i j)
  (e : ¬nextLook.res.full (w.afterHubs.ofAxis i))
include r₀' e

theorem narrow_leader :
    j = w.childHub i ∧
    nextLook.guide.layout v.L v.order n Fin.val j = prior v.order n j := by
  have y := w.cold_slot nextLook (mt (nextLook.guide.hot i).mp e)
    (nextLook.same_cluster.mpr r₀'.same) r₀'.active
  have q := w.scan_sealed g s₀ nextLook whole
  have p : j ∉ nextLook.guide.needed v.L := fun t =>
    y.2 ((nextLook.guide.hot j).mpr (nextLook.guide.needed_full q.toLedger t))
  exact ⟨y.1,by rw [Guide.layout,revised,ite_eq_right p,
    ite_eq_left ((nextLook.guide.normalized_all q r₀'.active).resolve_right p)]⟩

theorem below_pin (m : w.HighestPast v r_b i)
    (d : r_b (v.M (w.afterHubs.ofAxis i)).pin.val < r_b i.val) :
    ∀ y, Recall.Primary w.afterData v.L v.order i y →
      (Recall.tag nextLook.guide v.L v.order j).1 ≤ y.1 := by
  obtain ⟨u',l⟩ := w.narrow_leader g s₀ nextLook whole r₀' e
  have a := (w.scan_closed g s₀ nextLook.res whole).1.living nextLook.guide r₀'.active
  rw [u',childHub,w.afterHubs.own] at a
  have f := (m a).2
  rw [← u'] at f
  rintro _ (⟨h,_⟩|⟨k,h,q,rfl⟩)
  · exact (d.not_ge (f (.inl h))).elim
  have z : v.order j ≤ v.order k :=
    le_of_not_gt fun y => d.not_ge (f (.inr ⟨k,h,y,q⟩))
  simp only [Recall.tag,l,Recall.slot,Guide.prior]
  gcongr

end

end Look

end NR53.Front
