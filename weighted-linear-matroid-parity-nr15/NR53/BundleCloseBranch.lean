import NR53.BundleRestTrace
import NR53.BundleLapName
import NR53.GannetSupply
import NR53.BundleIntakeProgramme

/-! Compressed surviving-rank search from the original physical and logical invariants. -/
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

set_option maxHeartbeats 1200000 in
theorem close_branch (packetFiles : w.Docket) (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (r : w.Memorized ρ base (oldRead p.2.1.1.1)) (y : w.Indexed (oldRead p.2.1.1.1) p.2.1.1.2)
    (n₀ : w.Names ρ (ρ i₁) u names) (end₀ : w.Stops ρ Z₀ (ρ i₁) u b)
    (q : w.Account d β (w.eligible ρ Z₀ (ρ i₁)) u zₐ b V)
    (s : w.Watches (w.eligible ρ Z₀ (ρ i₁)) u (Bundle.contents b₀ sₐ))
    (h : w.Houses ρ (ρ i₁) (ρ i₁) names u S β p) (a' : InputOK w.afterHubs a₀)
    (e : Output π₀ x d) (o : Log.Shows J S' G σ w.ranksIn ρ)
    (u' : w.TracksMarks J G zₐ.1.2 (zₐ.1.2,board))
    (t₀ : Together a₀ b₀) (o₀ : Organized b₀ sₐ) (k₀ : 1 ≤ β)
    (space : p.1.1.2.1.2 + (3*n-b) < OrderTree.limit p.1.1.1) :
    let A := w.eligible ρ Z₀ (ρ i₁+1)
    let l := unmarked a₀ (setup x n β) ((p,zₐ.1.2,board),sₐ) i₁.val
    let conf := packetFiles.settingsAt β J G (badgePast p.2.1.2.1 G i₁.val) base
    ∃ v k z l' T t j k' c', w.OrdinaryStart i₁ u v k ∧
      w.UsesMemo (oldRead p.2.1.1.1) p.2.1.1.2 names i₁ u v ∧
      Delayed.Chain w.afterHubs A w.fixedOld u v k ∧ w.afterHubs.permits v.M i₁ ∧
      w.Houses ρ (ρ i₁) (ρ i₁+1) names v S β l.1.1 ∧
      w.Traversed a₀ conf b₀ ρ (ρ i₁) (ρ i₁+1) names d β A V v z l l' S T (b+k) t j k' c' := by
  let conf := packetFiles.settingsAt β J G (badgePast p.2.1.2.1 G i₁.val) base
  obtain ⟨v,k,j,y',l,t,h₀,q₀⟩ := w.begin_prior g m f a c r y n₀ end₀ q s h a'
    (priorityOf a₀ conf) board
  let v₁ := unmarked a₀ (setup x n β) ((p,zₐ.1.2,board),sₐ) i₁.val
  have z₁ : displayAt a₀ conf b₀ v₁ v₁ =
      solitary a₀ (setup x n β) p i₁.val (zₐ.1.2,board) (Bundle.contents b₀ sₐ) :=
    mark_start a₀ conf (shown b₀ ((p,zₐ.1.2,board),sₐ)) i₁.val
  rw [← z₁] at q₀
  obtain ⟨z,l',T,t',j',k',c',rest⟩ :=
    w.traverse packetFiles (base:=base) (f₀:=v₁) (b₀:=b₀) e o (w.past_allows a o h.heads β) a'
      (w.old_excluded ρ Z₀ _) q₀ h₀ u' t₀ o₀ k₀ (seed_space a₀ (setup x n β) (zₐ.1.2,board) sₐ i₁.val k space)
  exact ⟨v,k,z,l',T,t',j',k',c',j,y',l,t,h₀,rest⟩

/-! Retain the cache invariant for all future insertions in the deterministic surviving-rank program. -/
section
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}

set_option maxHeartbeats 1900000 in
theorem indexed_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (PriorInput F × Bundle.Directory) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P) (packetFiles : w.Docket)
      {π₀ : Alarm.Plan} {d : Alarm.Record} {β J b : ℕ} {names base rₐ : Mem ℕ}
      {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {S S' : Finset ℕ}
      {G : Log.Book} {σ : Fin n → Bool} {a : Front.Data F} {s : Pause F} {h : Bundle.Directory}
      {V : w.afterHubs.Resolution} {u : Delayed.Desk F w.peel.Tops (Fin n)}
      {A : Scope.Plate F} {ℓ : ℕ} {i : Fin n} {supply : ScanSupply F},
      FitsSupply supply x n β → Ranked w.guide ρ → w.Timetable ρ Z → Function.Injective ρ →
      w.guide.active i → ¬w.opening (w.parts.ofAxis i) →
      Output π₀ x d → Log.Shows J S' G σ w.ranksIn ρ →
      w.Memorized ρ base (oldRead s.1.1.2.1.1.1) → w.Indexed (oldRead s.1.1.2.1.1.1) s.1.1.2.1.1.2 →
      w.Ranks ρ rₐ → InputOK w.afterHubs a → a.2.2.1 = shine ℓ A → 1 ≤ β →
      Together a h → Organized h s.2 → Bundle.Indexed s.2 →
      w.AtRest d β ρ Z (ρ i) u b V S names a J G (shown h s) → spaceLeft n b s →
      let m := packetFiles.manualAt β J G base
      let y := prog.run (priorInput a (switchManual m (provision x n β supply)) A ℓ d.1 s i.val,h)
      let H₀ := pauseHeight s
      ∃ v z T names' r k t j c,
        w.Processed a m h d β ρ Z names i V S T s y.1 u v z b r k t j c ∧
        w.Amortized β ρ (ρ i) u s (ρ i+1) z y.1 t 1 c ∧
        w.AtRest d β ρ Z (ρ i+1) z (b+r+k) V T names' a J G (shown h y.1) ∧
        Bundle.Indexed y.1.2 ∧ sameCatalog s y.1 ∧ spaceLeft n (b+r+k) y.1 ∧
        y.1.1.1.1.1.2.1.2 ≤ s.1.1.1.1.2.1.2 + k ∧
        y.2 + C*prepay H₀ T ≤ C*((t+2)*explicitRate β J H₀ ℓ + prepay H₀ S) := by
  obtain ⟨p,C,out⟩ := switch_branch F
  refine ⟨p,C+1,Nat.succ_pos _,?_⟩
  intro n U H _ D R x P w packetFiles π₀ d β J b names base rₐ ρ Z S S' G σ a s h V u A ℓ i
    supply ok₀ g tm inj act survives ev file memo indexed ranks valid grid pos together organized fresh q cap
  let m := packetFiles.manualAt β J G base
  obtain ⟨v,r,z,f,T,t,j,k,c,start,used,first,perm,house,rest⟩ :=
    w.close_branch packetFiles (sₐ:=s.2) (b₀:=h) g tm inj act survives memo indexed q.labels q.stop q.state
      q.watch q.house valid ev file (board:=s.1.2.2) q.marks together organized pos cap
  obtain ⟨l,run,cut⟩ := rest.run
  have e := out (m:=m) (y:=s) (i:=i.val) (d:=d.1) (L:=provision x n β supply) ok₀.1 ok₀.2 run grid pos cut
  have a₁ : w.Processed a m h d β ρ Z names i V S T s
      (p.run (priorInput a (switchManual m (provision x n β supply)) A ℓ d.1 s i.val,h)).1 u v z b r k t j c :=
    w.branch_record (f₁:=f) start used first perm house rest e.1
  obtain ⟨time,last,y,save⟩ := a₁.logical
  have bill := w.amortize_settled (w.settle_survived y g tm inj act survives q.stop valid rfl) save
  obtain ⟨nm,done⟩ := Survived.closed w y g tm inj act ranks valid (w.shift_source β) q
  have v₀ := w.prior_preserved y.rest cap
  refine ⟨v,z,T,nm,r,k,t,j,c,a₁,bill,done,?_,?_,?_,?_,?_⟩
  · rw [e.1]
    exact run.indexed fresh
  · have d₀ := v₀.1
    rw [← y.result] at d₀
    exact d₀
  · have d₀ := v₀.2
    rw [← y.result] at d₀
    exact d₀
  · change (shown h (p.run (priorInput a (switchManual m (provision x n β supply)) A ℓ d.1 s i.val,h)).1).1.1.1.1.2.1.2 ≤ _
    rw [y.result]
    have a₃ := y.rest.slots
    change _ ≤ (seedDesk a m.1.2.1 s.1.1 i.val).1.1.2.1.2 + k at a₃
    rw [(seed_grant a m.1.2.1 s.1.1 i.val).1] at a₃
    exact a₃
  apply (Nat.add_le_add_right (e.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))) _).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left (C+1) (w.branch_charge (man:=m) (f₂:=s) (i:=i.val) rest ℓ)

/-! Support is preserved through the surviving branch, including its initial wake. -/
section
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}

theorem Processed.evolves
    (z : w.Processed a₀ man b₀ d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂) :
    Evolves f₂.1.2.1 f₃.1.2.1 := by
  obtain ⟨_,f,y,_⟩ := z.logical
  obtain ⟨_,r,_⟩ := y.rest.run
  have h := march_evolves r
  have e : f₃.1.2.1 = f.1.2.1 := congrArg (fun z : Pause F => z.1.2.1) y.result
  rw [e]
  exact h

end

end

end NR53.Front.Look
