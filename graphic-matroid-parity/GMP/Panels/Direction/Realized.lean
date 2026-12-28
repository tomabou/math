import GMP.Panels.Direction.Progress
import GMP.Panels.Direction.Reach
import GMP.Panels.SignalCopies
import GMP.Panels.BagAdvance
import GMP.Panels.Direction.Labels

/-! Link the endpoint of a realized interval to an old live position.
Surviving labels retain vitality when one transports them backwards in time. -/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


/-- True liveness, before temporary pending-row deletions. -/
abbrev Alive (B : h.Bag) (r : Row n m) := Short.Vital (B.view false).virtual r

noncomputable def tint (B : h.Bag) (r : Row n m) :=
  Direction.gamma (B.view false).virtual r

theorem Alive.on (hr : B.Alive r) : B.sense false r := by
  cases hr with
  | leaf _ source => exact ((B.view false).source_iff _).mp source |>.1
  | up contact _ => exact (B.display contact).1

theorem Alive.before (Y : (B.view false).Day Z) (live : (B.next Y).Alive r) :
    B.Alive r :=
  Direction.live_before (B.advance Y) ((B.view false).copies (B.supported false))
    ((B.next Y).view false).restrict live

theorem alive_iff (eq : h.rank r = h.rank w) :
    (B.view false).virtual.Possible r w ↔
      B.Alive r ∧ B.Alive w ∧ B.tint r ≠ B.tint w :=
  Direction.possible_iff eq

theorem source_alive {i : h.roots} (free : i.val ∈ B.free) :
    B.Alive (h.position (.inl i) false) := by
  have read := h.first_read (.inl i)
  have zero : h.rank (h.position (.inl i) false) = 0 := h.rank_of read
  exact .leaf zero (((B.view false).source_iff _).mpr ⟨(B.at_root read).mpr free,zero⟩)

theorem alive_real {a b : h.Badge} (p : (B.view false).physical.Possible a b) :
    ∃ y, h.same a.row y ∧ B.Alive y := by
  obtain ⟨y,member,_,_,proof⟩ := ((B.view false).copies (B.supported false)).neighbors p
  exact ⟨y,(((B.view false).peers_mem ((B.view false).left_on p)).mp member).1,
    (Short.Vital.of_route proof.choose_spec).1⟩

theorem picked_alive (Y : (B.view false).Day Z) (i : Scene.Day.Cell k) :
    ∃ y, h.same (Scene.Day.pick Z i) y ∧ B.Alive y := by
  let d := Scene.Day.stepOf i
  have le : d.2.val+1 ≤ k+1 := d.2.isLt
  have pair : (B.view false).physical.Possible
      (h.realToken (Z (d.2.val+1)).1) (h.realToken (Z (d.2.val+1)).2) :=
    Y.track.path.possible _ le
  have eq : ∀ r, (h.realToken r).row = r := by
    intro z
    unfold realToken
    split <;> rfl
  unfold Scene.Day.pick rowOf
  split
  · have l := alive_real pair
    rw [eq] at l
    exact l
  have r := alive_real pair.swap
  rw [eq] at r
  exact r
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


def Started (B : h.Bag) (g : h.Group) : Prop :=
  ∃ r, B.Alive r ∧ ∃ u : h.Draft, h.unpack r = some (.inr u) ∧ u.group = g ∧ u.step = 1

theorem Reachable.initial (reach : B.Reachable) (live : B.Alive r) :
    h.emptyBag.Alive r := by
  induction reach with
  | start => exact live
  | advance before _ Y _ ih => exact ih (Alive.before Y live)

theorem begins (Y : (B.view false).Day Z) (empty : B.count g = 0)
    (after : 0 < (B.next Y).count g) : B.Started g := by
  obtain ⟨i,group,first⟩ := (B.interval Y.relabel.1).mpr
    (show B.count g < 1 ∧ 1 ≤ (B.next Y).count g from ⟨by omega,after⟩)
  obtain ⟨r,same,ok⟩ := picked_alive Y i
  have high := (h.same_level same).symm.trans (Y.pick_level i)
  obtain ⟨u,read⟩ := h.unpack_draft (r := r) (by omega)
  obtain ⟨_,eq,st⟩ := h.same_drafts same (Y.pick_read i) read
  exact ⟨r,ok,u,read,eq.trans group,st.trans first⟩

theorem Reachable.activated (reach : D.Reachable) (used : 0 < D.count g) :
    h.emptyBag.Started g := by
  induction reach with
  | start =>
    rw [h.empty_count] at used
    omega
  | @advance B _ before _ Y _ ih =>
    rcases Nat.eq_zero_or_pos (B.count g) with zero|pos
    · obtain ⟨r,alive,proof⟩ := begins Y zero used
      exact ⟨_,before.initial alive,proof⟩
    exact ih pos

def Opened (B D : h.Bag) : Prop :=
  ∀ g, B.count g = 0 → 0 < D.count g → B.Started g

theorem Opened.today (Y : (B.view false).Day Z) : B.Opened (B.next Y) :=
  fun _ => begins Y

theorem Opened.since (reach : D.Reachable) : h.emptyBag.Opened D :=
  fun _ _ => reach.activated
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem before_midpoint (read : h.unpack r = some (.inr u))
    (short : h.rank r ≤ k) : second r = false := by
  apply Bool.eq_false_iff.mpr
  intro eq
  have h₁ := (h.ready read).2 eq
  have h₂ := h.degree read
  omega

theorem Started.direct (start : B.Started (.inr p))
    (low : h.rank (h.loc (.inr p) 1 false none) ≤ k)
    (ok : h.readyAt (.inr p) 1 false) :
    B.Alive (h.loc (.inr p) 1 false none) := by
  obtain ⟨r,live,u,read,group,first⟩ := start
  have small : h.rank r ≤ k := by
    rw [h.degree read,group,first,← h.loc_rank ok (q:=none) trivial]
    exact low
  have zero : u.key = none := by
    have cert := u.exit
    rw [group] at cert
    cases e : u.key with
    | none => rfl
    | some x =>
      rw [e] at cert
      exact cert.elim
  have eq := h.at_loc read
  rw [group,first,before_midpoint read small,zero] at eq
  exact eq.symm ▸ live

theorem Started.first_low (start : B.Started (.inl J)) :
    ∃ r, B.Alive r ∧ h.Low J (h.base J.val) r := by
  obtain ⟨r,live,u,read,group,first⟩ := start
  have low : h.altitude (.inl J) 1 ≤ k := by
    rw [altitude,h.peak_birth]
    exact h.start_le (h.peak J)
  have grade : h.rank r = h.base J.val+1 := by
    rw [h.degree read,group,first,indexLevel,min_eq_left,altitude,h.peak_birth]
    unfold inAltitude
    omega
  refine ⟨r,live,⟨u,read,group⟩,grade,(Scene.descends_iff read).mpr ?_⟩
  have bound := h.start_le (h.peak J)
  rw [group,first]
  exact ⟨low.trans (Nat.le_succ _),before_midpoint read (by omega)⟩

theorem scanned_low (sc : h.scanned J j x) (available : h.present (.inl J) j)
    (level : h.altitude (.inl J) j ≤ k) :
    h.Low J (h.level x-1) (h.loc (.inl J) j false (some x)) ∧
      h.rank (h.loc (.inl J) j false (some x)) = h.level x := by
  have ok : h.readyAt (.inl J) j false := ⟨available,by simp⟩
  have key : h.copy (.inl J) j (some x) := sc
  have read := h.loc_read ok key
  have grade : h.rank (h.loc (.inl J) j false (some x)) = h.level x := by
    rw [h.loc_rank ok key,indexLevel,min_eq_left,altitude,h.peak_birth]
    · exact sc.2.2.symm
    unfold inAltitude
    omega
  have pos := sc.2.2
  have jpos := available.2.1
  refine ⟨⟨⟨_,read,rfl⟩,by omega,(Scene.descends_iff read).mpr ?_⟩,grade⟩
  exact ⟨level.trans (Nat.le_succ _),h.loc_side available key⟩
end GMP.Panels.FrozenChart.Bag
