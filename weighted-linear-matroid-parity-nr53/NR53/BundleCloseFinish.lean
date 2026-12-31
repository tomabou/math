import NR53.BundleBriefLine
import NR53.BundleRestTrace
import NR53.BundleArrivalSparse
import NR53.BundleOpenWide
import NR53.GannetSupply
import NR53.BundlePaidCharge
import NR53.BundleIntakeProgramme
import NR53.BundleReachScale

/-! Final unrestricted permission with only a direct notification on the nonempty endpoint list. -/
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

set_option maxHeartbeats 1300000 in
theorem traverse_final (packetFiles : w.Docket) (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (e : w.Ranks ρ rₐ) (ev : Output π₀ x d) (o : Log.Shows J S' G σ w.ranksIn ρ)
    (valid : InputOK w.afterHubs a₀) (high : 1 ≤ β)
    (r : w.Roster b₀) (org : Organized b₀ f₂.2) (l : Listed n f₂.1.2.1 ids)
    (q : w.AtRest d β ρ Z₀ n u b V S names a₀ J G (shown b₀ f₂)) (cap : spaceLeft n b f₂)
    (base : Mem ℕ) :
    let h := packetFiles.settingsAt β J G (badgeAll G) base
    let j := finalLine a₀ h f₂ ids
    ∃ v f' T t z k c, w.Traversed a₀ h b₀ ρ n n names d β Set.univ V u v j f' S T b t z k c := by
  let h := packetFiles.settingsAt β J G (badgeAll G) base
  let j := finalLine a₀ h f₂ ids
  have y := w.unrestricted g m V q.stop (fun _ a => (e _ a).2)
  have batch := w.vacant_account q.state q.house valid y (w.final_quiet e q.stop q.state.good)
  have allow := badge_all (n:=n) (setup x n β) G
  have now := w.close_ready ev e batch q.stop.done allow l (priorityOf a₀ h)
  have run : w.Running d β Set.univ u (frontOf a₀ (displayAt a₀ h b₀ j j)) b V
      (priorityOf a₀ h) := by
    dsimp only [j,finalLine]
    rw [sparse_view]
    exact ⟨now,w.final_watch e q.watch⟩
  have stop : ∀ i ∈ (Set.univ : Set (Fin n)), i ∉ w.unpassed ρ n := by
    intro i _ t
    obtain ⟨a,v⟩ := w.unpassed_iff.mp t
    exact (e i a).2.not_ge v
  exact w.traverse packetFiles (f₀:=j) (base:=base) (b₀:=b₀) ev o allow valid
    stop run q.house q.marks (r.together w valid) org high cap

/-! Closing the last batch produces an entire mathematical scan and the actual remaining table with its amortized expense. -/
def stow (f : LineUp F) : Pause F := (f.1,f.2.2.2)

theorem terminal_done
    (z : w.Traversed a₀ h₁ b₀ ρ n n names d β Set.univ V u v₃
      (finalLine a₀ h₁ f₂ ids) f₁ S T₁ b t j k j₂)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (idx : w.Ranks ρ rₐ)
    (a : InputOK w.afterHubs a₀)
    (l : w.AtRest d β ρ Z₀ n u b V S names a₀ J G (shown b₀ f₂))
    (e : h₁.1.2.2.2.2 = β) :
    let y := stow f₁
    w.Entire ρ Z₀ n u v₃ b k ∧
    w.Process Set.univ (priorityOf a₀ h₁) u v₃ k j₂ ∧
    w.Houses ρ n n names v₃ T₁ β y.1.1 ∧
    sameCatalog f₂ y ∧
    More (Reserve.seed x.1.1.1.1.1.2 d) y.1.2.1 (2*orderedCost (setup x n β) v₃.L) ∧
    w.ReadyBook y.1.2.1 v₃.L ∧
    w.Amortized β ρ n u f₂ n v₃ y t (2*ids.1+1) j₂ := by
  obtain ⟨_,d₀,_⟩ := z.logical
  obtain ⟨_,path,_⟩ := d₀.run
  have g₀ : f₁.1.1.2.1 = f₂.1.1.2.1 := path.labels.1
  have r (i : Fin n) (p : w.guide.active i) := (idx i p).2
  have q := w.unrestricted g m V l.stop r
  have h := w.final_hot g m idx l.stop v₃
  refine ⟨⟨r,l.stop,Process.chain w d₀.history,Process.done w d₀.history⟩,d₀.history,d₀.mixed,
    ⟨d₀.height,congrArg Prod.fst g₀,congrArg (fun y : Keys => y.2.1) g₀⟩,d₀.state.now.lists,d₀.state.now.ready,?_⟩
  exact w.sparse_bill (f₂:=f₂) (f₃:=stow f₁) (i:=ids.1) (sₐ:=f₂.2) (p:=f₂.1.1)
    (uₐ:=finalMail a₀ h₁ f₂.1.1 f₂.1.2.1 ids) z q h l.house a e (Nat.le_succ _)
    rfl rfl (Nat.le_add_right _ _) (final_length ..)

/-! Uniform deterministic terminal code, including the last uncapped mathematical scan and the actual amortized cost. -/
set_option maxHeartbeats 1250000 in
theorem terminal_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (Bundle.Request F) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P) (packetFiles : w.Docket)
      {π₀ : Alarm.Plan} {d : Alarm.Record} {β J b : ℕ} {names base rₐ : Mem ℕ}
      {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {S S' : Finset ℕ}
      {G : Log.Book} {σ : Fin n → Bool} {a : Front.Data F} {s : Pause F} {h : Bundle.Directory}
      {V : w.afterHubs.Resolution} {u : Delayed.Desk F w.peel.Tops (Fin n)}
      {A : Scope.Plate F} {ℓ : ℕ} {ds : Ids} {supply : ScanSupply F},
      FitsSupply supply x n β → Ranked w.guide ρ → w.Timetable ρ Z → w.Ranks ρ rₐ →
      Output π₀ x d → Log.Shows J S' G σ w.ranksIn ρ →
      InputOK w.afterHubs a → a.2.2.1 = shine ℓ A → 1 ≤ β →
      w.Roster h → Organized h s.2 → Listed n s.1.2.1 ds →
      w.AtRest d β ρ Z n u b V S names a J G (shown h s) → spaceLeft n b s →
      let m := packetFiles.settingsAt β J G (badgeAll G) base
      let y := prog.run (Bundle.request a (changeDesk m (provision x n β supply).1) A ℓ h s d.1 ds (provision x n β supply) 0 (fun _ => false))
      let H₀ := pauseHeight s
      ∃ v T k t c, w.Entire ρ Z n u v b k ∧ w.Process Set.univ (priorityOf a m) u v k c ∧
        w.Houses ρ n n names v T β y.1.1.1 ∧ sameCatalog s y.1 ∧
        y.1.1.1.1.1.2.1.2 ≤ s.1.1.1.1.2.1.2 + k ∧ b+k ≤ 3*n ∧
        Evolves s.1.2.1 y.1.1.2.1 ∧
        More (Reserve.seed x.1.1.1.1.1.2 d) y.1.1.2.1 (2*orderedCost (setup x n β) v.L) ∧
        w.ReadyBook y.1.1.2.1 v.L ∧
        w.Amortized β ρ n u s n v y.1 t (2*ds.1+1) c ∧
        Notes s.1.1 y.1.1.1 t ∧
        y.2 + C*prepay H₀ T ≤ C*((t+2+volume s.1.2.1 m (fun _ => false) ds)*
          explicitRate β J H₀ ℓ + prepay H₀ S) := by
  obtain ⟨p,C,out⟩ := switch_grant F false
  refine ⟨p,C+1,Nat.succ_pos _,?_⟩
  intro n U H _ D R x P w packetFiles π₀ d β J b names base rₐ ρ Z S S' G σ a s h V u A ℓ ds
    supply ok₀ g tm ranks ev file valid grid high roster org listed q cap
  let m := packetFiles.settingsAt β J G (badgeAll G) base
  obtain ⟨v,f,T,t,j,k,c,z⟩ := w.traverse_final packetFiles g tm ranks ev file valid high roster org listed q cap base
  obtain ⟨i,r,l⟩ := z.run
  have e := out (a:=a) (h:=m) (b:=h) (z:=s) (d:=ds) (s:=shiftSource x n β)
    (i:=0) (y:=fun _ => false) (n:=d.1) (L:=provision x n β supply) ok₀.1 ok₀.2 r grid high l
  obtain ⟨whole,pr,loc,fixed,lists,ok,bill⟩ := w.terminal_done z g tm ranks valid q rfl
  dsimp only
  rw [e.1]
  obtain ⟨_,last,_⟩ := z.logical
  have reach := r.evolves
  refine ⟨v,T,k,t,c,whole,pr,loc,fixed,last.slots,(Nat.le_add_right ..).trans last.state.now.bound,reach,lists,ok,bill,
    ⟨(route_notes r).valid,(route_notes r).length⟩,?_⟩
  apply (Nat.add_le_add_right (e.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))) _).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left (C+1) (w.intake_charge (f₂:=s) z rfl (fun _ => false) ds ℓ)

/-! No list is supplied to the terminal program. It constructs, deduplicates and consumes the list in a single run. -/
set_option maxHeartbeats 1800000 in
theorem finish_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (FinalInput F) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P) (packetFiles : w.Docket)
      {π₀ : Alarm.Plan} {d : Alarm.Record} {β J b : ℕ} {names base rₐ : Mem ℕ}
      {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {S S' : Finset ℕ}
      {G : Log.Book} {σ : Fin n → Bool} {a : Front.Data F} {s : Pause F} {h : Bundle.Directory}
      {V : w.afterHubs.Resolution} {u : Delayed.Desk F w.peel.Tops (Fin n)}
      {A : Scope.Plate F} {ℓ : ℕ} {supply : ScanSupply F},
      FitsSupply supply x n β → Ranked w.guide ρ → w.Timetable ρ Z → w.Ranks ρ rₐ →
      Output π₀ x d → Log.Shows J S' G σ w.ranksIn ρ →
      InputOK w.afterHubs a → a.2.2.1 = shine ℓ A → 1 ≤ β →
      w.Roster h → Organized h s.2 → Evolves (Reserve.seed x.1.1.1.1.1.2 d) s.1.2.1 →
      w.AtRest d β ρ Z n u b V S names a J G (shown h s) → spaceLeft n b s →
      let m := packetFiles.settingsAt β J G (badgeAll G) base
      let y := prog.run (d,Bundle.request a (changeDesk m (provision x n β supply).1) A ℓ h s d.1 Reserve.blank.1 (provision x n β supply) 0 (fun _ => false))
      let H₀ := pauseHeight s
      ∃ (v : Delayed.Desk F w.peel.Tops (Fin n)), ∃ T k t c e, let r := 2*d.1 + 2*orderedCost (setup x n β) v.L
        w.Entire ρ Z n u v b k ∧ w.Process Set.univ (priorityOf a m) u v k c ∧
        w.Houses ρ n n names v T β y.1.1.1 ∧ sameCatalog s y.1 ∧
        y.1.1.1.1.1.2.1.2 ≤ s.1.1.1.1.2.1.2 + k ∧ b+k ≤ 3*n ∧
        Evolves s.1.2.1 y.1.1.2.1 ∧
        More (Reserve.seed x.1.1.1.1.1.2 d) y.1.1.2.1 (2*orderedCost (setup x n β) v.L) ∧
        w.ReadyBook y.1.1.2.1 v.L ∧
        w.Amortized β ρ n u s n v y.1 t e c ∧ e ≤ 4*d.1+4*r+1 ∧
        Notes s.1.1 y.1.1.1 t ∧
        y.2 + C*prepay H₀ T ≤ C*((t+2+lastAllotment d.1 r β)*
          explicitRate β J H₀ ℓ + prepay H₀ S) := by
  obtain ⟨p,C,pos,out⟩ := terminal_program F
  obtain ⟨z,K,y⟩ := fill_program F
  refine ⟨z.seq p,C+K,by omega,?_⟩
  intro n U H _ D R x P w packetFiles π₀ d β J b names base rₐ ρ Z S S' G σ a s h V u A ℓ
    supply ok₀ g tm ranks ev file valid grid high roster org history q cap
  let m := packetFiles.settingsAt β J G (badgeAll G) base
  let i := x.1.1.1.1.1.2
  let ds := (nearbyList i d s.1.2.1).1
  let src := (d,Bundle.request a (changeDesk m (provision x n β supply).1) A ℓ h s d.1 Reserve.blank.1 (provision x n β supply) 0 (fun _ => false))
  have eq : (z.run src).1 = Bundle.request a (changeDesk m (provision x n β supply).1) A ℓ h s d.1 ds (provision x n β supply) 0 (fun _ => false) :=
    (y src).1
  have a₁ := out w packetFiles (base:=base) (s:=s) (ds:=ds) ok₀ g tm ranks ev file valid grid high roster org
    (nearby_listed n history) q cap
  obtain ⟨v,T,k,t,c,whole,pr,loc,fixed,slots,live,reach,lists,ok,bill,ns,time⟩ := a₁
  have initial := seed_more i d
  have h₀ := reach.before (history.more.choose_spec.good (initial.good good_base)) (initial.trans lists)
  have len := nearby_size i d h₀
  have cost := last_allocation i d m h₀
  dsimp only [Code.run]
  rw [eq]
  refine ⟨v,T,k,t,c,2*ds.1+1,whole,pr,loc,fixed,slots,live,reach,lists,ok,bill,?_,ns,?_⟩
  · change ds.1 ≤ _ at len
    omega
  exact Bundle.prepend pos (by unfold explicitRate;omega) time (y src).2 cost

end NR53.Front.Look
