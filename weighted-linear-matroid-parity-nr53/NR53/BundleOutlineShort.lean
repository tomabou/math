import NR53.GannetSupply
import NR53.BundlePaidCharge
import NR53.BundleIntakeProgramme
import NR53.PlainMemoPick

/-! Uniform deterministic opening code with restored names, cut, side caches and physical time. -/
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

set_option maxHeartbeats 1550000 in
theorem opening_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (Bundle.Request F) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P) (packetFiles : w.Docket)
      {π₀ : Alarm.Plan} {d : Alarm.Record} {β J b : ℕ} {names base rₐ : Mem ℕ}
      {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {S S' : Finset ℕ}
      {G : Log.Book} {σ : Fin n → Bool} {a : Front.Data F} {s : Pause F} {h : Bundle.Directory}
      {V : w.afterHubs.Resolution} {u : Delayed.Desk F w.peel.Tops (Fin n)}
      {A : Scope.Plate F} {ℓ : ℕ} {i : Fin n} {ds : Ids} {ptr : Head.Pointers} {supply : ScanSupply F},
      FitsSupply supply x n β → Ranked w.guide ρ → w.Timetable ρ Z → Function.Injective ρ →
      w.guide.active i → w.opening (w.parts.ofAxis i) → w.Ranks ρ rₐ →
      Output π₀ x d → Log.Shows J S' G σ w.ranksIn ρ →
      InputOK w.afterHubs a → a.2.2.1 = shine ℓ A → 1 ≤ β →
      w.Roster h → Organized h s.2 → Bundle.Indexed s.2 → w.Stamps u s.2 ptr →
      w.Conforms base → w.Memorized ρ base (oldRead s.1.1.2.1.1.1) →
      w.Brief i base (oldRead s.1.1.2.1.1.1) ds → Simple ds →
      w.AtRest d β ρ Z (ρ i) u b V S names a J G (shown h s) → spaceLeft n b s →
      let m := packetFiles.manualAt β J G base
      let v₀ := priorMap m s i.val
      let y := prog.run (Bundle.request a (changeDesk v₀ (provision x n β supply).1) A ℓ h s d.1 ds (provision x n β supply) i.val (flagsAt x n))
      let H₀ := pauseHeight s
      let p' := pullBack (enroll h s.2 ds) y.1.2 ptr
      ∃ v T names' k t c,
        w.Process (w.eligible ρ Z (ρ i+1)) (priorityOf a v₀) u v k c ∧
        w.Amortized β ρ (ρ i) u s (ρ i+1) v y.1 t (2*ds.1+1) c ∧
        w.AtRest d β ρ Z (ρ i+1) v (b+k) V T names' a J G (shown h y.1) ∧
        Organized h y.1.2 ∧ Bundle.Indexed y.1.2 ∧ sameCatalog s y.1 ∧ spaceLeft n (b+k) y.1 ∧
        y.1.1.1.1.1.2.1.2 ≤ s.1.1.1.1.2.1.2 + k ∧
        Evolves s.1.2.1 y.1.1.2.1 ∧
        w.Stamps v y.1.2 p' ∧ Head.credit y.1.2 p' ≤ Head.credit s.2 ptr + 2*ds.1 ∧
        Notes s.1.1 y.1.1.1 t ∧
        y.2 + C*prepay H₀ T ≤ C*((t+2+volume s.1.2.1 v₀ (flagsAt x n) ds)*
          explicitRate β J H₀ ℓ + prepay H₀ S) := by
  obtain ⟨p,C,out⟩ := switch_grant F true
  refine ⟨p,C+1,Nat.succ_pos _,?_⟩
  intro n U H _ D R x P w packetFiles π₀ d β J b names base rₐ ρ Z S S' G σ a s h V u A ℓ i ds ptr
    supply ok₀ g tm inj act op ranks ev file valid grid high roster org idx st cf memo brief us q cap
  let m := packetFiles.manualAt β J G base
  let v₀ := priorMap m s i.val
  obtain ⟨v,f,T,t,j,k,c,z⟩ := w.traverse_opening packetFiles g tm inj act op ranks ev file valid high
    roster org idx cf memo brief us q cap
  obtain ⟨l,r,cut⟩ := z.run
  have e := out (a:=a) (h:=v₀) (b:=h) (z:=s) (d:=ds) (s:=m.1.2)
    (i:=i.val) (y:=flagsAt x n) (n:=d.1) (L:=provision x n β supply) ok₀.1 ok₀.2 r grid high cut
  have z' : w.Opens a m h d β ρ Z names i V S T s u v b t j k c ds f := z
  obtain ⟨nm,done⟩ := z'.named w g tm inj act ranks valid (w.shift_source β) q
  obtain ⟨pr,bill,d₀,k₀,s₀,p₀⟩ := z'.account w g tm inj act op q valid rfl idx st
  obtain ⟨fixed,space⟩ := z'.preserved w cap
  dsimp only
  rw [e.1]
  obtain ⟨_,last,_⟩ := Traversed.logical z'
  have reach := r.evolves
  refine ⟨v,T,nm,k,t,c,pr,bill,done,d₀,k₀,fixed,space,last.slots,reach,s₀,p₀,⟨(route_notes r).valid,(route_notes r).length⟩,?_⟩
  apply (Nat.add_le_add_right (e.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))) _).trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left (C+1) (w.intake_charge (f₂:=s) z rfl (flagsAt x n) ds ℓ)

/-! Index the maximum saved parent and the largest child representative separately from the light lists. -/
section
variable {top₀ : Mem ℕ} {lit₀ : Reserve.Index}

def PeakPins (base old pins : Mem ℕ) :=
  ∀ i, w.savedAt old i →
    ∃ j, w.parts.ofAxis j = w.parts.ofAxis i ∧ w.savedAt old j ∧
      pins (w.guide.stage.pin i).val = j.val ∧ base i.val ≤ base j.val

theorem PeakPins.indexed (p : w.PeakPins base old pins) : w.Indexed old pins := by
  intro i s
  obtain ⟨j,g,t,r,_⟩ := p i s
  exact ⟨j,g,t,r⟩

theorem PeakPins.pick (p : w.PeakPins base old pins)
    (g : Ranked w.guide ρ) (memo : w.Memorized ρ base old)
    (a : w.guide.active i₁) (o : w.opening (w.parts.ofAxis i₁)) :
    ∃ k : Fin n, w.parts.ofAxis k = w.parts.ofAxis i₁ ∧
      w.savedAt old k ∧ pins i₁.val = k.val := by
  obtain ⟨i,q,l,z⟩ := w.saved_pick g memo a (w.opening_new ρ a o rfl) (p.indexed w)
  rw [(w.low_active a (by rw [w.shortening _ o];decide)).2] at l
  exact ⟨i,q,⟨z.1,by
    rcases z.2 with ⟨r,_⟩|⟨_,_,_,_,r,_⟩ <;> omega⟩,l⟩

structure Outline (base top : Mem ℕ) (lit : Reserve.Index) : Prop where
  exacts : ∀ i : Fin n, Exact (lit i.val)
  lights : ∀ i : Fin n, w.guide.active i → w.opening (w.parts.ofAxis i) →
    ∀ k, hit (lit i.val) k ↔ ∃ j : Fin n, j.val = k ∧
      w.parts.ofAxis j = w.parts.ofAxis i ∧ flagsAt x n j.val = true
  tallest : ∀ i : Fin n, w.guide.active i → w.opening (w.parts.ofAxis i) →
    ∃ j : Fin n, w.parts.ofAxis j = w.parts.ofAxis i ∧ top i.val = (w.childHub j).val ∧
      ∀ k : Fin n, w.parts.ofAxis k = w.parts.ofAxis i → base k.val ≤ base j.val

def shortList (top pins : Mem ℕ) (lit : Reserve.Index) (i : ℕ) :=
  (enter (enter (enter (lit i) i) (top i)) (pins i)).1

/-! The light part, pivot, and two representatives suffice, with all duplicate axes removed. -/
theorem short_hit (e : Exact (lit₀ i)) (k : ℕ) :
    occurs (shortList top₀ pins lit₀ i) k ↔
      ((hit (lit₀ i) k ∨ k = i) ∨ k = top₀ i) ∨ k = pins i := by
  change hit (enter (enter (enter (lit₀ i) i) (top₀ i)) (pins i)) k ↔ _
  rw [((e.enter i).enter _).enter_hit,(e.enter i).enter_hit,e.enter_hit]

theorem short_simple (e : Exact (lit₀ i)) :
    Simple (shortList top₀ pins lit₀ i) :=
  (((e.enter _).enter _).enter _).1

theorem short_len (top pins : Mem ℕ) (lit : Reserve.Index) (i : ℕ) :
    (shortList top pins lit i).1 ≤ (lit i).1.1 + 3 := by
  have := (enter_len (lit i) i).2
  have := (enter_len (enter (lit i) i) (top i)).2
  have := (enter_len (enter (enter (lit i) i) (top i)) (pins i)).2
  unfold shortList
  omega

theorem Outline.brief (d : w.Outline base top₀ lit₀)
    (p : w.PeakPins base old pins) (g : Ranked w.guide ρ) (memo : w.Memorized ρ base old)
    (a : w.guide.active i₁) (o : w.opening (w.parts.ofAxis i₁)) :
    w.Brief i₁ base old (shortList top₀ pins lit₀ i₁.val) := by
  have e := d.exacts i₁
  have x' := short_hit (pins:=pins) (top₀:=top₀) e
  obtain ⟨j,l,r,z⟩ := d.tallest i₁ a o
  obtain ⟨k,t,s,y⟩ := p.pick w g memo a o
  constructor
  · intro i h
    rcases (x' _).mp h with ((v|v)|v)|v
    · obtain ⟨u,f,q,_⟩ := (d.lights i₁ a o i).mp v
      exact ⟨_,f,q⟩
    · exact ⟨i₁,v.symm,rfl⟩
    · exact ⟨w.childHub j,(v.trans r).symm,(w.parent_of_child (w.afterHubs.own _)).trans l⟩
    · exact ⟨k,(v.trans y).symm,t⟩
  · exact (x' _).mpr (.inl (.inl (.inr rfl)))
  · intro i f h
    exact (x' _).mpr (.inl (.inl (.inl ((d.lights i₁ a o _).mpr ⟨i,rfl,f,h⟩))))
  · exact ⟨j,l,(x' _).mpr (.inl (.inr r.symm)),z⟩
  · intro i f h
    obtain ⟨u,q,v,b,u'⟩ := p i h
    have c : w.guide.stage.pin i = i₁ :=
      (congrArg Subtype.val f).trans (w.low_active a (by rw [w.shortening _ o];decide)).2
    rw [c] at b
    exact ⟨u,q.trans f,v,u',(x' _).mpr (.inr b.symm)⟩

end

end NR53.Front.Look
