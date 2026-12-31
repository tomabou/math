import NR53.SilentReadCross
import NR53.SilentEditMerge

/-! An explicit activation stores the unique new header at the unmerged hub. -/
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
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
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
variable {pool : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}

theorem file_wake (h : w.Filed ρ N old pins names tips u.L u.M d₀ k)
    (a : InputOK w.afterHubs a₀) (fr : Delayed.Frame V u.M u.L u.order)
    (l : ¬(u.M (w.afterHubs.ofAxis i₁)).live)
    (q : Delayed.First w.afterData u.L u.order i₁ t z₀) :
    w.Filed ρ N old pins names tips u.L (wake w.afterHubs u.M i₁ t z₀)
      (Reserve.openAt a₀ d₀ i₁.val t) k := by
  have eq : w.afterHubs.leader (wake w.afterHubs u.M i₁ t z₀) = w.afterHubs.leader u.M :=
    funext (fr.wake_leader l)
  refine ⟨h.height,by rw [eq];exact h.tree,fun g => ?_⟩
  rw [eq,Reserve.openAt,a.hub,Reserve.put]
  dsimp only
  by_cases m : g = w.afterHubs.ofAxis i₁
  · subst g
    rw [fr.alone _ (mt (fr.touched _) l),wake_here,Reserve.addr,store_same,Described]
    dsimp only
    rw [ite_eq_right (fr.pos q.issued).ne']
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Reserve.title]
    split
    next e => exact decide_eq_true (congrArg Fin.val e)
    next e => exact decide_eq_false (mt Fin.ext e)
  have n : w.afterHubs.leader u.M g ≠ w.afterHubs.ofAxis i₁ := by
    intro p
    have r := fr.anchor g
    rw [p] at r
    exact m (fr.dead l r).symm
  rw [store_other _ _ (show Reserve.addr w.afterHubs (w.afterHubs.leader u.M g) ≠
    (w.afterHubs.hub (w.afterHubs.ofAxis i₁)).val from (Reserve.addr_inj _).ne n),wake_away m]
  exact h.cells g

def setDir (p : Tablet F) (d : Reserve.Dir) (j : ℕ) : Tablet F :=
  (p.1,p.2.1,d,pushId j p.2.2.2)
def awakenAt (a : Front.Data F) (p : Tablet F) (i t : ℕ) :=
  setDir p (Reserve.openAt a p.2.2.1 i t) (a.2.1 i)

theorem house_wake (h : w.Houses ρ N B names u S k p)
    (a : InputOK w.afterHubs a₀) (fr : Delayed.Frame V u.M u.L u.order)
    (l : ¬(u.M (w.afterHubs.ofAxis i₁)).live)
    (q : Delayed.First w.afterData u.L u.order i₁ t z₀) :
    w.Houses ρ N B names (u.wakeAt w.afterHubs i₁ t z₀) S k (awakenAt a₀ p i₁.val t) :=
  ⟨h.frontier,h.mixed,h.slips,h.heads,
    ⟨h.labels.source,h.labels.stamped,h.labels.vacant⟩,w.file_wake h.directory a fr l q⟩

/-! The sparse directory supports a single step up the parent chain, with the old header read before the union. -/
section
variable {ids : Ids}

def liftDir (a : Front.Data F) (s : Strip F) (b : Keys) (d : Reserve.Dir) (k i j : ℕ) :=
  sealHeader s b d (Union.merge d.1 k (a.2.1 j) (a.2.1 i))
    (keyAt a (exposed s b d) k j)

theorem file_pull (h : w.Filed ρ N old pins names tips A M d₀ k)
    (r : Tracks w.afterHubs (exposed s₀ pool d₀) M k) (a : InputOK w.afterHubs a₀)
    (fr : Delayed.Sheet V M) (l : (M (w.afterHubs.ofAxis j₁)).live) (i : Fin n) :
    w.Filed ρ N old pins names tips A (pull w.afterHubs M i j₁)
      (liftDir a₀ s₀ pool d₀ k i.val j₁.val) k := by
  have b := (r.pull_ok a fr l i).tree
  rw [liftDir,r.name a]
  exact w.file_join h r fr l
    (Or.inr rfl : Hubs.hit M (two w.afterHubs M i j₁) (w.afterHubs.ofAxis j₁)) b

def raisePart (a : Front.Data F) (p : Tablet F) (k i : ℕ) :=
  setDir p (liftDir a p.1 p.2.1 p.2.2.1 k i (Reserve.boss (asOffice a p) k i - 1))
    (Reserve.keyAt a p.2.2.1 k (Reserve.boss (asOffice a p) k i - 1))

theorem house_climb (h : w.Houses ρ N B names u S k p)
    (a : InputOK w.afterHubs a₀) (fr : Delayed.Frame V u.M u.L u.order)
    (q : w.afterHubs.permits u.M i₁)
    (z : Pressure w.afterData w.afterHubs u.M u.L u.order i₁) :
    ∃ j, u.L.used j ∧ u.order j = (u.M (w.afterHubs.ofAxis i₁)).time ∧
      w.Houses ρ N B names (u.pullAt w.afterHubs i₁ j) S k (raisePart a₀ p k i₁.val) := by
  have m := w.as_office fr h a
  obtain ⟨j,l,e,_⟩ := fr.can_rise q z
  have y : Reserve.boss (asOffice a₀ p) k i₁.val = j.val+1 := by
    rw [Reserve.boss,m.card_eq]
    change (asOffice a₀ p).1.2.1 (u.M (w.afterHubs.ofAxis i₁)).time = _
    rw [← e,m.writes.back _ l]
  rw [raisePart,y,Nat.add_sub_cancel]
  exact ⟨j,l,e,h.frontier,h.mixed,h.slips,h.heads,
    ⟨h.labels.source,h.labels.stamped,h.labels.vacant⟩,
    w.file_pull h.directory m.links a fr.toSheet (fr.permits _ l).1 i₁⟩

/-! During a parent ascent the chronology does not change. A positive explicit override exactly simulates the ordinary directory update. -/
section
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}

theorem view_put (v : Reserve.Header) (s : Strip F) (a : Keys) (d : Reserve.Dir)
    (j : ℕ) (l : v.2.1 ≠ 0) :
    exposed s a (Reserve.put d j v) = Reserve.put (exposed s a d) j v := by
  refine Prod.ext rfl (funext fun i => ?_)
  change presentTitle s a (Reserve.put d j v) i = store (presentTitle s a d) j v i
  by_cases e : i = j
  · subst i
    simp only [presentTitle,Reserve.put,store_same,ite_eq_right l]
  rw [store_other _ _ e]
  simp only [presentTitle,Reserve.put,store_other _ _ e]

theorem view_seal (l : (atKey (exposed s₀ pool d₀) j₀).2.1 ≠ 0) :
    exposed s₀ pool (sealHeader s₀ pool d₀ link j₀) =
      Reserve.retitle (exposed s₀ pool d₀) link j₀ := by
  exact view_put _ _ _ (link,d₀.2) _ l

/-! The parent accessed by the same inverse-time read is already live. This discharges the positivity required by the physical override. -/
theorem view_raise (h : w.Houses ρ N B names u S k p)
    (a : InputOK w.afterHubs a₀) (fr : Delayed.Frame V u.M u.L u.order)
    (q : w.afterHubs.permits u.M i₁)
    (z : Pressure w.afterData w.afterHubs u.M u.L u.order i₁) :
    asOffice a₀ (raisePart a₀ p k i₁.val) =
      Reserve.climb (asOffice a₀ p) k i₁.val := by
  have m := w.as_office fr h a
  obtain ⟨j,l,e,_⟩ := fr.can_rise q z
  have y : Reserve.boss (asOffice a₀ p) k i₁.val = j.val+1 := by
    rw [Reserve.boss,m.card_eq]
    change (asOffice a₀ p).1.2.1 (u.M (w.afterHubs.ofAxis i₁)).time = _
    rw [← e,m.writes.back _ l]
  have v : (Reserve.card (asOffice a₀ p) k j.val).2.1 ≠ 0 := by
    rw [m.card_eq]
    exact Nat.ne_of_gt (fr.permits _ l).1
  rw [raisePart,Reserve.climb,y,Nat.add_sub_cancel]
  exact Prod.ext rfl (view_seal (j₀:=Reserve.keyAt a₀ (exposed p.1 p.2.1 p.2.2.1) k j.val)
    (s₀:=p.1) (pool:=p.2.1) (d₀:=p.2.2.1) v)

/-! Describe an ascent by the tests and physical steps on the sparse directory. Each true test also gives the exact projected update. -/
inductive Stairs (a : Front.Data F) (q : Reserve.Index) (k i : ℕ) :
    Tablet F → ℕ → Tablet F → Prop
  | stop {p : Tablet F} (e : Reserve.check (Reserve.launch (asOffice a p) q k i) = false) :
    Stairs a q k i p 0 p
  | more {p s : Tablet F} {t : ℕ} (e : Reserve.check (Reserve.launch (asOffice a p) q k i) = true)
      (v : asOffice a (raisePart a p k i) = Reserve.climb (asOffice a p) k i)
      (u : Stairs a q k i (raisePart a p k i) t s) : Stairs a q k i p (t+1) s

theorem Stairs.fixed (h : Stairs a₀ Q k i p t p') :
    p'.1 = p.1 ∧ p'.2.1 = p.2.1 := by
  induction h with
  | stop => exact ⟨rfl,rfl⟩
  | more _ _ _ ih => exact ih

theorem Stairs.ascent (h : Stairs a₀ Q k i p t p') :
    Reserve.Ascent Q k i (asOffice a₀ p) (asOffice a₀ p') t := by
  induction h with
  | stop e => exact .halt e
  | @more r s t e v u ih =>
    refine .more e ?_
    rw [Reserve.Ascent,v] at ih
    exact ih

end

end

end NR53.Front.Look
