import NR53.BundleOpenPart
import NR53.BundleWatchDirectory
import NR53.BundleOpenNames
import NR53.BundleFlagsKeep
import NR53.BundleWatchSleeping
import NR53.BundleBriefFinal

/-! The fresh members of the priority class have no permitted posting at the initial cut. The physical agenda starts empty. -/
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

theorem opening_quiet (f : Function.Injective ρ) (a : w.guide.active i₁)
    (c : w.opening (w.parts.ofAxis i₁))
    (q : w.Stops ρ Z₀ (ρ i₁) u b) (t : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u) :
    w.quietPosts (w.eligible ρ Z₀ (ρ i₁+1)) u := by
  intro i g v
  rcases (w.opening_iff f a c i).mp g with k|k
  · exact q.done.1 i k v
  have e := (t.zone.hub _ v.1).1
  exact (w.opening_new ρ a c ((w.hub_part i).trans k) e).elim

theorem final_quiet (a : w.Ranks ρ rₐ) (q : w.Stops ρ Z₀ n u b)
    (t : Delayed.Good V (w.eligible ρ Z₀ n) w.fixedOld u) :
    w.quietPosts Set.univ u := by
  intro i _ v
  refine q.done.1 i ⟨?_,fun h => (a i h).2⟩ v
  rw [← w.hub_part i]
  exact (t.zone.hub _ v.1).1

def unloaded (a : Front.Data F) (β : ℕ) (p : Tablet F) (Q : Reserve.Index) :=
  fromTable a p Q (Reserve.nil,wideMask a β p)

theorem vacant_account (q : w.Account d β L u zₐ b V) (h : w.Houses ρ N B names u S β p)
    (v : InputOK w.afterHubs a₀) (t : Delayed.Good V L' w.fixedOld u) (y : w.quietPosts L' u) :
    w.Account d β L' u (unloaded a₀ β p zₐ.1.2) b V :=
  ⟨⟨⟨q.reached,w.as_office t.frame h v,q.ready,q.lists⟩,
    ⟨fun g => (w.wideMask_spec t.frame h v g).mp,fun i g a => (g.2 (y i g.1 a)).elim⟩⟩,t,q.bound⟩

def decode (p : Tablet F) := nameAt p.1 p.2.1.2.2

theorem decoded (h : w.Houses ρ N B names u S β p) (q : w.Names ρ N u names) :
    w.Names ρ N u (decode p) := by
  refine ⟨rfl,rfl,?_⟩
  intro i a l
  obtain ⟨j,k,t⟩ := q.first i a l
  have v := w.label_read h.labels h.mixed (.inr ⟨i,a,l,rfl⟩) p.1.2.2
  refine ⟨j,k,?_⟩
  change nameAt ((p.1.1.1,p.1.1.2),p.1.2.1,p.1.2.2) _ _ = _
  rw [h.frontier,v,t]

/-! The physical list appends only existing representatives. Its expansion covers exactly the newly admitted waiting axes. -/
theorem entered_organized (r : w.Roster b₀) (o : Organized b₀ sₐ)
    (l : Bundle.Indexed sₐ) (ids : Ids) : Organized b₀ (enroll b₀ sₐ ids) := by
  apply r.organized w (l.enroll _ _)
  intro v i t
  exact ((enroll_hit l _ _ _ _).mp t).elim ((o v).present i) And.right

theorem entered_stamps (h : w.Stamps u sₐ ptr) (b₀ : Bundle.Directory) (ids : Ids) :
    w.Stamps u (enroll b₀ sₐ ids) ptr := by
  intro v
  rw [enroll_at]
  exact (h v).more _ _

theorem entered_iff (r : w.Roster b₀) (l : Bundle.Indexed sₐ)
    (q : w.Brief i₁ base old ids) (p : w.PriorityRule (flagsAt x n) base r_b)
    (v : Bool) (i : Fin n) :
    hit (sideAt (Bundle.contents b₀ (enroll b₀ sₐ ids)) v) i.val ↔
      hit (sideAt (Bundle.contents b₀ sₐ) v) i.val ∨
        w.parts.ofAxis i = w.parts.ofAxis i₁ ∧ w.guide.velocity i = 1 ∧ w.dye i = v := by
  rw [r.hit_iff w,r.hit_iff w,enroll_hit l]
  constructor
  · rintro ⟨z,t⟩
    rcases z with a|⟨a,_⟩
    · exact .inl ⟨a,t⟩
    exact .inr ⟨(w.hub_part i).symm.trans (q.group w a),t⟩
  rintro (⟨a,t⟩|⟨a,t⟩)
  · exact ⟨.inl a,t⟩
  have e := ((r v (w.childHub i).val).2 i.val).mpr ⟨i,rfl,rfl,t⟩
  exact ⟨.inr ⟨q.covers w p a,lt_of_le_of_lt (Nat.zero_le _) e.choose_spec.1⟩,t⟩

theorem entered_watch (r : w.Roster b₀) (l : Bundle.Indexed sₐ)
    (q : w.Brief i₁ base old ids) (p : w.PriorityRule (flagsAt x n) base r_b)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (h : w.opening (w.parts.ofAxis i₁))
    (s : w.Watches (w.eligible ρ Z₀ (ρ i₁)) u (Bundle.contents b₀ sₐ)) :
    w.Watches (w.eligible ρ Z₀ (ρ i₁+1)) u (Bundle.contents b₀ (enroll b₀ sₐ ids)) := by
  intro v
  constructor
  · rw [contents_side];exact expand_exact ..
  · intro i g
    have v₀ := g
    rw [contents_side,expand_hit] at v₀
    obtain ⟨k,_,t⟩ := v₀
    obtain ⟨j,rfl,_⟩ := ((r v k).2 _).mp t
    rcases (w.entered_iff r l q p _ _).mp g with d|⟨d,b⟩
    · obtain ⟨y,⟨e,b₁⟩,z⟩ := (s v).inside _ d
      exact ⟨y,⟨(w.opening_iff f a h y).mpr (.inl e),b₁⟩,z⟩
    exact ⟨j,⟨(w.opening_iff f a h j).mpr (.inr d),b⟩,rfl⟩
  · rintro i ⟨j,m⟩ t
    apply (w.entered_iff r l q p _ _).mpr
    exact ((w.opening_iff f a h i).mp j).imp (fun l => (s v).required i ⟨l,m⟩ t) (fun l => ⟨l,m⟩)

/-! Physical inputs for a nonempty opening and for the final unrestricted grant. No membership array over all axes is initialized. -/
def sparseLine (p : Tablet F) (m : Log.Marks) (l : Inbox) (s : Sides) : LineUp F :=
  ((p,m),(Reserve.nil,fun _ => false),l,s)

def openingMail (a : Front.Data F) (h : Splice.Settings F) (p : Tablet F) (Q : Reserve.Index)
    (Y : Mem Bool) (d : Ids) :=
  notifyRank (unloaded a h.1.2.2.2.2 p Q) (rulesOf h) (priorityOf a h) Y
    (oldRead p.2.1.1.1) (decode p) d

def openingLine (a : Front.Data F) (h : Splice.Settings F) (g : Bundle.Directory)
    (f : Pause F) (i : ℕ) (Y : Mem Bool) (d : Ids) :=
  let p := withdraw f.1.1 i
  sparseLine p f.1.2 (openingMail a h p f.1.2.1 Y d) (enroll g f.2 d)

def finalMail (a : Front.Data F) (h : Splice.Settings F) (p : Tablet F) (Q : Reserve.Index)
    (d : Ids) :=
  directPass (unloaded a h.1.2.2.2.2 p Q) (rulesOf h) (priorityOf a h) (fun _ => false) d

def finalLine (a : Front.Data F) (h : Splice.Settings F) (f : Pause F) (d : Ids) :=
  sparseLine f.1.1 f.1.2 (finalMail a h f.1.1 f.1.2.1 d) f.2

def badgeAll (G : OrderTree.Log.Book) : Badge := ((true,fun _ => 0),G,0)

theorem badge_all (c : Reserve.Config F) (G : OrderTree.Log.Book) :
    Reserve.Allows (Set.univ : Set (Fin n)) (applies c (badgeAll G)) := fun _ =>
  iff_of_true rfl (Set.mem_univ _)

theorem sparse_view (a : Front.Data F) (h : Splice.Settings F) (g : Bundle.Directory)
    (p : Tablet F) (m : Log.Marks) (l : Inbox) (s : Sides) :
    let f := sparseLine p m l s
    frontOf a (displayAt a h g f f) =
      (unloaded a h.1.2.2.2.2 p m.1,l,Bundle.contents g s) := by
  simp only [sparseLine,displayAt,frontOf,tableOf,overlay,Reserve.Splice.layer,Bool.or_false,
    Bundle.virtual,presented,readFlags,unloaded]

end NR53.Front.Look
