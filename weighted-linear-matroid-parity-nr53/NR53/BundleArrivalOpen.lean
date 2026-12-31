import NR53.BundleOpenNames
import NR53.BundleMailDominates
import NR53.LadderRankTransfer
import NR53.BundleAddSimple
import NR53.SilentHopData
import NR53.BundleBriefLine
import NR53.BundleRestTrace
import NR53.BundlePriorStamps

/-! Translate the single saved maximum to a valid representative for the implicit members of an opening. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}

theorem Brief.sub (q : w.Brief i₁ base old ids)
    (f : Function.Injective ρ) (a : w.guide.active i₁)
    (c : w.opening (w.parts.ofAxis i₁)) (e : w.Ranks ρ rₐ) (β : ℕ) :
    ∀ i, occurs ids i → occurs (rankBin x n β rₐ (ρ i₁)) i := by
  intro i p
  obtain ⟨j,rfl,h⟩ := q.inside i p
  exact (w.opening_bin f a c e j).mpr h

theorem Brief.represents (q : w.Brief i₁ base old ids)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (V : w.afterHubs.Resolution)
    (f : Function.Injective ρ) (a : w.guide.active i₁)
    (c : w.opening (w.parts.ofAxis i₁)) (e : w.Ranks ρ rₐ)
    (t : w.Stops ρ Z₀ (ρ i₁) u b) (y : w.Names ρ (ρ i₁) u names)
    (p : w.PriorityRule (flagsAt x n) base r_b) (s : w.Memorized ρ base old) (β : ℕ) :
    Reserve.Represents w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld r_b
      (rankBin x n β rₐ (ρ i₁)) ids (indirect (setup x n β) (flagsAt x n)) (names ∘ old) := by
  refine ⟨q.sub w f a c e β,?_⟩
  intro i k z
  have h := (e i₁ a).2
  have r := (w.newcomer_iff e h).mp k
  have v := (w.opening_bin f a c e i).mp k.2.2.1
  have b₀ : old i.val ≠ 0 := fun h => z ((congrArg names h).trans y.absent)
  obtain ⟨j,b₁,⟨d₀,d₁⟩,b₂,l⟩ := q.top i v ⟨r.2.2.1,b₀⟩
  have ij := v.trans b₁.symm
  obtain ⟨b₃,v₀⟩ := p.suffix i j ij r.2.2.2 b₂
  have r' : w.Newcomer ρ (ρ i₁) (flagsAt x n) j :=
    ⟨w.opening_new ρ a c b₁,⟨i₁,a,lt_add_one _,b₁.symm⟩,d₀,b₃⟩
  exact ⟨j,(w.newcomer_iff e h).mpr r',v₀,p.order i j r.2.2.1 d₀ b₂,
    w.translated_nonzero (r_c:=names) g m V t y (s.saved j _ r'.1 r'.2.1 d₀ d₁),l⟩

/-! The actual short two-pass notification is complete at a full opening. -/
theorem Brief.ready (u₀ : w.Brief i₁ base old ids) (us : Simple ids)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁)
    (c : w.opening (w.parts.ofAxis i₁)) (e : w.Ranks ρ rₐ)
    (ev : Output π₀ x d) (t : w.Stops ρ Z₀ (ρ i₁) u b) (y : w.Names ρ (ρ i₁) u names)
    (p : w.PriorityRule (flagsAt x n) base r_b) (s : w.Memorized ρ base old)
    (q : w.Account d β (w.eligible ρ Z₀ (ρ i₁+1)) u zₐ b V)
    (v : Reserve.Allows (w.eligible ρ Z₀ (ρ i₁+1)) Y₀) :
    w.ReadyNow d β (w.eligible ρ Z₀ (ρ i₁+1)) u zₐ b V r_b
      (notifyRank zₐ (policy n x β Y₀) r_b (flagsAt x n) old names ids) := by
  have h := (e i₁ a).2
  have l₀ := w.at_direct (zₐ:=zₐ) ev q.toBuffer v r_b (flagsAt x n) ids
  have l := us.direct (u₀.sub w f a c e β) l₀
    (fun i j => u₀.direct w a c ((w.opening_bin f a c e i).mp j))
  have j := w.summary_valid g m V t h f e y p s l
  have d₀ := u₀.represents w g m V f a c e t y p s β
  obtain ⟨k,v₁⟩ := represented_saved (w₀:=zₐ) q.state (w.admission v) l j d₀
    (w.add_rank e h) t.done
  exact ⟨q,k,v₁⟩

/-! The rank priority of the physical strip is the proven award, computed at a single index for each use. -/
theorem award_read (h : InputOK w.afterHubs a₀) (i : Fin n) :
    priorityOf a₀ (settings x n β J G cert base) i.val = awardAt x n base i.val := by
  rw [w.award_eq]
  change tab _ n (boosted (setup x n β) a₀ base) i.val = _
  rw [tab_in _ _ i.isLt,boosted,h.hub]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,w.setup_old]
  rfl

theorem award_rule (h : InputOK w.afterHubs a₀) (q : w.Conforms base) :
    w.PriorityRule (flagsAt x n) base (priorityOf a₀ (settings x n β J G cert base)) := by
  have a := w.priority_rule q
  refine ⟨a.suffix,?_,?_⟩
  · intro i j u y t
    rw [w.award_read h,w.award_read h]
    exact a.order i j u y t
  intro i v b c y z
  rw [w.award_read h,w.award_read h]
  exact a.shear i v b c y z

/-! Run an opening from one small list and the old cut. No charged loop uses the full part as its rank bin. -/
set_option maxHeartbeats 1500000 in
theorem traverse_opening (packetFiles : w.Docket) (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁)
    (c : w.opening (w.parts.ofAxis i₁)) (e : w.Ranks ρ rₐ) (ev : Output π₀ x d)
    (o : Log.Shows J S' G σ w.ranksIn ρ)
    (valid : InputOK w.afterHubs a₀) (high : 1 ≤ β)
    (r : w.Roster b₀) (org : Organized b₀ f₂.2) (l : Bundle.Indexed f₂.2)
    (p : w.Conforms base) (s : w.Memorized ρ base (oldRead f₂.1.1.2.1.1.1))
    (u₀ : w.Brief i₁ base (oldRead f₂.1.1.2.1.1.1) ids) (us : Simple ids)
    (q : w.AtRest d β ρ Z₀ (ρ i₁) u b V S names a₀ J G (shown b₀ f₂))
    (cap : spaceLeft n b f₂) :
    let h := priorMap (packetFiles.manualAt β J G base) f₂ i₁.val
    let j := openingLine a₀ h b₀ f₂ i₁.val (flagsAt x n) ids
    ∃ v f' T t z k c', w.Traversed a₀ h b₀ ρ (ρ i₁) (ρ i₁+1) names d β
      (w.eligible ρ Z₀ (ρ i₁+1)) V u v j f' S T b t z k c' := by
  let z := badgePast f₂.1.1.2.1.2.1 G i₁.val
  let h := packetFiles.settingsAt β J G z base
  let j := openingLine a₀ h b₀ f₂ i₁.val (flagsAt x n) ids
  have house := w.house_drop (i₁:=i₁) q.house f a
  have allow := w.past_allows (Z₀:=Z₀) a o house.heads β
  have y := w.lift_cut g m q.state.good q.stop.done
  have batch := w.vacant_account q.state house valid y (w.opening_quiet f a c q.stop q.state.good)
  have rule := w.award_rule (J:=J) (G:=G) (cert:=z) (β:=β) valid p
  have now := u₀.ready w us g m f a c e ev q.stop (w.decoded house q.labels) rule s batch allow
  have watch := w.entered_watch r l u₀ rule f a c q.watch
  have run : w.Running d β (w.eligible ρ Z₀ (ρ i₁+1)) u
      (frontOf a₀ (displayAt a₀ h b₀ j j)) b V (priorityOf a₀ h) := by
    dsimp only [j,openingLine]
    rw [sparse_view]
    exact ⟨now,watch⟩
  exact w.traverse packetFiles (f₀:=j) (base:=base) (cert:=z) (b₀:=b₀) ev o allow valid
    (w.old_excluded ρ Z₀ _) run house q.marks (r.together w valid)
    (w.entered_organized r org l ids) high cap

/-! The first representative of an opening determines the old name without changing its physical endpoint. -/
def launch (a : Front.Data F) (m : Manual F) (b : Bundle.Directory) (s : Pause F)
    (i : ℕ) (Y : Mem Bool) (d : Ids) :=
  openingLine a (priorMap m s i) b s i Y d

def Opens (a : Front.Data F) (m : Manual F) (h : Bundle.Directory) (d : Alarm.Record)
    (β : ℕ) (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) (names : Mem ℕ)
    (i : Fin n) (V : w.afterHubs.Resolution) (S T : Finset ℕ)
    (s : Pause F) (u v : Delayed.Desk F w.peel.Tops (Fin n))
    (b t j k c : ℕ) (ds : Ids) (f : LineUp F) :=
  w.Traversed a (priorMap m s i.val) h ρ (ρ i) (ρ i+1) names d β (w.eligible ρ Z (ρ i+1)) V
    u v (launch a m h s i.val (flagsAt x n) ds) f S T b t j k c

theorem Opens.named
    (z : w.Opens a₀ man b₀ d β ρ Z₀ names i₁ V S T₁ f₂ u v₃ b t j k j₂ ids f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (idx : w.Ranks ρ rₐ)
    (a' : InputOK w.afterHubs a₀) (s : w.ShiftsCorrect (shiftsOf man.1.2))
    (l : w.AtRest d β ρ Z₀ (ρ i₁) u b V S names a₀ J G (shown b₀ f₂)) :
    let y := oldOutput a₀ man f₂ i₁.val f₁
    ∃ names', w.AtRest d β ρ Z₀ (ρ i₁+1) v₃ (b+k) V T₁ names'
      a₀ man.1.1.1 man.1.1.2 (shown b₀ y) := by
  obtain ⟨_,r,_⟩ := Traversed.logical z
  dsimp only
  rw [oldOutput,show f₂.1.1.1.2.1 = u.next from l.house.frontier]
  exact ⟨_,w.rest_named (k₁':=0) g m f a idx s a' l.labels l.stop .nil r⟩

theorem Opens.preserved
    (z : w.Opens a₀ man b₀ d β ρ Z₀ names i₁ V S T₁ f₂ u v₃ b t j k j₂ ids f₁)
    (l : spaceLeft n b f₂) :
    let y := oldOutput a₀ man f₂ i₁.val f₁
    sameCatalog f₂ y ∧ spaceLeft n (b+k) y := by
  obtain ⟨_,r,_⟩ := Traversed.logical z
  obtain ⟨_,path,_⟩ := r.run
  have e : f₁.1.1.2.1 = f₂.1.1.2.1 := path.labels.1
  have a := congrArg Prod.fst e
  have g := congrArg (fun y : Keys => y.2.1) e
  have cap := w.rest_space r l
  exact ⟨⟨r.height,a,g⟩,cap⟩

end NR53.Front.Look
