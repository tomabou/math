import NR53.AlarmAxes
import NR53.AlarmRead

/-! Positive directed records are exactly the strict decreasing pairs, with their doubled contact times. Stored nonpositive records may remain, and are discarded on demand. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}

section

theorem doubled_pos {q : ℤ} : 0 < doubled q i ↔ 0 < q := by
  unfold doubled;split <;> omega

theorem Speeds.approaching (e : Speeds u V) (l : legal u x) (a : approach V x) :
    V true (row x) + V false (col x) < 0 := by
  rw [← slackAt_eq,slackAt,a.1]
  exact (slope_pos (e.pair l).2).mp a.2

theorem Speeds.orient (e : Speeds u V) (a : j < rows u) (l : i < cols u)
    (r : V true j + V false i < 0) :
    ∃ b, approach V (directed b j i) := by
  rcases (decreasing (e true j a) (e false i l)).mp r with g|g
  · exact ⟨true,g⟩
  · exact ⟨false,g⟩

namespace Synced
variable (s₀ : Synced u P K t Q V)
include s₀

theorem target (e : legal u x) :
    level (side P x.1 x.2.1).1 = slope (V (!x.1) x.2.1) := by
  rw [s₀.clocks.1 _ _ e.2]
  exact level_eq (slope_lt (s₀.rates.pair e).2)

theorem decode_key (r : registered u P K x) :
    legal u x ∧ approach V x ∧ alarm u P K x = stampAt Q V x := by
  obtain ⟨a,g,k⟩ := registered_iff.mp r
  have l : legal u x := by
    refine ⟨a.2,?_⟩
    by_contra! e
    rw [s₀.clocks.2 _ _ e a.1] at g
    exact (lt_irrefl 0 g)
  rw [s₀.target l] at g
  obtain ⟨b,j⟩ := s₀.sound x l k
  refine ⟨l,⟨b,g⟩,?_⟩
  unfold alarm appointment stampAt slackAt
  rw [s₀.target l,s₀.clocks.1 _ _ l.2]
  change doubled (u.1 - (progress t (Q (!x.1) x.2.1) + (score K x:ℤ))) _ = _
  congr 1
  unfold progress
  unfold intercept at j
  omega

theorem encode_key (e : legal u x) (a : approach V x) (p : 0 < slackAt Q x) :
    registered u P K x := by
  apply registered_iff.mpr
  rw [s₀.target e]
  exact ⟨e.held s₀.covers,a.2,s₀.complete x e a.1 p⟩

theorem positive_iff :
    registered u P K x ∧ 0 < alarm u P K x ↔
    legal u x ∧ approach V x ∧ 0 < slackAt Q x := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨l,v,g⟩ := s₀.decode_key a
    rw [g,stampAt,doubled_pos] at b
    exact ⟨l,v,b⟩
  · rintro ⟨a,b,c⟩
    have z := s₀.encode_key a b c
    exact ⟨z,by rw [(s₀.decode_key z).2.2,stampAt,doubled_pos];exact c⟩

end Synced

end

/-! Relate the priority score to the elementary time bound for a single matrix entry. The matrix is accessed in the same orientation even when the column starts decreasing first. -/
def delayAt (p : ℕ) (Q V : Axis) (B : Grid F) (j i : ℕ) :=
  if B j i = 0 then p else
  allowedFor p (Q false i + Q true j) (V false i + V true j)

def Open (u : Plan) (Q V : Axis) (B : Grid F) :=
  ∀ j < rows u, ∀ i < cols u, B j i ≠ 0 →
    V true j + V false i < 0 → 0 < Q true j + Q false i

def Each (u : Plan) (p : ℕ) (Q V : Axis) (B : Grid F) (d : ℕ) :=
  ∀ j < rows u, ∀ i < cols u, d ≤ delayAt p Q V B j i

theorem open_of_unit (e : Each u p Q V B 1) : Open u Q V B := by
  intro j a i b c g
  specialize e j a i b
  rw [delayAt,ite_eq_right c,allowedFor] at e
  split_ifs at e <;> omega

theorem delay_iff (r : Speeds u V) (l : legal u x) (a : approach V x)
    (o : 0 < slackAt Q x) (e : B (row x) (col x) ≠ 0) (w : d ≤ p) :
    d ≤ delayAt p Q V B (row x) (col x) ↔ 2*(d:ℤ) ≤ stampAt Q V x := by
  rw [delayAt,ite_eq_right e,add_comm (Q false _),add_comm (V false _),
    ← slackAt_eq,← slackAt_eq (Q:=V)]
  unfold stampAt slackAt
  rw [a.1]
  simpa only [slack] using allowed (t:=0) (r.pair l).2 a.2
    (show 0 ≤ Q x.1 x.2.2 + Q (!x.1) x.2.1 from o.le) w

theorem Synced.safe_entry (s₀ : Synced u P K t Q V)
    (e : Safe u P K (blocks u B) D (2*(d:ℤ))) (o : Open u Q V B) (w : d ≤ p) :
    Each u p Q V B d := by
  intro j a i b
  by_cases c : B j i = 0
  · simpa [delayAt,c] using w
  by_cases m : V true j + V false i < 0
  · obtain ⟨g,l⟩ := s₀.rates.orient a b m
    have r : legal u (directed g j i) := legal_directed.mpr ⟨a,b⟩
    have v : 0 < slackAt Q (directed g j i) := by
      rw [slackAt_eq,row_directed,col_directed];exact o j a i b c m
    have h : B (row (directed g j i)) (col (directed g j i)) ≠ 0 := by simpa using c
    obtain ⟨y,q⟩ := s₀.positive_iff.mpr ⟨r,l,v⟩
    have f := e.2 _ y q (blocks_iff.mpr ⟨r,h⟩)
    rw [(s₀.decode_key y).2.2,← delay_iff s₀.rates r l v h w] at f
    simpa using f
  rw [delayAt,ite_eq_right c,allowedFor,ite_eq_left (by omega)]
  exact w

/-! The returned scalar, halved with integer division, is precisely the greatest whole step respecting all pair constraints and the independent deadline. This equality does not require an integrality hypothesis. -/
def duration (f : Result) := f.1.toNat / 2

theorem fixed_duration {f₀ : X → Result} (r : Fixed F f₀) :
    Fixed F (fun x => duration (f₀ x)) :=
  r.fst.clip.quot (.num 2)

theorem Synced.each_safe (s₀ : Synced u P K t Q V)
    (e : Each u p Q V B d) (w : d ≤ p) (v : 2*(d:ℤ) ≤ D) :
    Safe u P K (blocks u B) D (2*(d:ℤ)) := by
  refine ⟨v,fun y a r g => ?_⟩
  obtain ⟨l,h,b⟩ := s₀.positive_iff.mp ⟨a,r⟩
  have j := legal_iff.mp l
  rw [(s₀.decode_key a).2.2,← delay_iff s₀.rates l h b (blocks_iff.mp g).2 w]
  exact e _ j.1 _ j.2

theorem Found.rectangle (v : Found u P K z (blocks u B) (2*(h:ℤ)) f k)
    (s₀ : Synced u P K t Q V) (o : Open u Q V B) (l : h ≤ p) (d : ℕ) :
    d ≤ duration f ↔ d ≤ h ∧ Each u p Q V B d := by
  have b : 0 ≤ f.1 := (v.width 0).mpr ⟨by omega,fun _ _ t _ => t.le⟩
  rw [show d ≤ duration f ↔ 2*(d:ℤ) ≤ f.1 by unfold duration;omega,v.width]
  constructor
  · intro e
    have r := e.1
    have a : d ≤ h := by omega
    exact ⟨a,s₀.safe_entry e o (a.trans l)⟩
  · rintro ⟨a,e⟩
    exact s₀.each_safe e (a.trans l) (by omega)

theorem Found.twice (a : Found u P K z r₀ (2*(h:ℤ)) f k)
    (e : ∀ y, registered u P K y → 0 < alarm u P K y → r₀ y = true →
      Even (alarm u P K y)) : f.1 = 2*(duration f:ℤ) := by
  have b : 0 ≤ f.1 := (a.width 0).mpr ⟨by omega,fun _ _ t _ => t.le⟩
  obtain ⟨r,g⟩ := a.integral ⟨h,by omega⟩ e
  unfold duration
  omega

/-! All remaining intercepts survive the global advance, including sources facing a target of slope zero. A discarded source-target registration cannot become strictly positive again without a new activation. -/
def flow (Q V : Axis) (d : ℕ) : Axis :=
  fun b i => move (Q b i) (V b i) d
def elapseBoth (z : Banks) (d : ℕ) : Banks := (elapse z.1 d,elapse z.2 d)
def laterBoth (P : Clocks) (d : ℕ) : Clocks := (later P.1 d,later P.2 d)

theorem elapse_side : side (elapseBoth z d) b = elapse (side z b) d := by cases b <;> rfl
theorem later_side : side (laterBoth P d) b = later (side P b) d := by cases b <;> rfl

theorem Both.later (e : Both u P K z) :
    Both u (laterBoth P d) K (elapseBoth z d) := by
  intro b
  rw [elapse_side,later_side]
  exact (e b).elapse

theorem Aligned.flow (e : Aligned u P t Q V) (w : Speeds u V) :
    Aligned u (laterBoth P d) (t+d) (Alarm.flow Q V d) V := by
  constructor
  · intro b j l
    rw [later_side]
    exact later_eq (w _ _ l) (e.1 b j l)
  · intro b j r h
    rw [later_side]
    exact e.2 b j r h

theorem slack_flow (e : V x.1 x.2.2 = -1) (l : Rate (V (!x.1) x.2.1)) :
    slackAt (flow Q V d) x = slackAt Q x - d*(slope (V (!x.1) x.2.1):ℤ) := by
  unfold slackAt flow
  rw [e,slack_eq (t:=0) l,slack]

theorem above_iff (r : Rate (V (!x.1) x.2.1)) (a : approach V x) :
    0 < slackAt (flow Q V d) x ↔ 2*(d:ℤ) < stampAt Q V x := by
  rw [slack_flow a.1 r,sub_pos,stampAt,lt_iff_le_and_ne,
    lt_iff_le_and_ne]
  exact and_congr (crossing r a.2 _) (not_congr (crossing_eq r a.2 _))

theorem frozen_iff (r : Rate (V (!x.1) x.2.1)) (a : approach V x) :
    slackAt (flow Q V d) x = 0 ↔ 2*(d:ℤ) = stampAt Q V x := by
  rw [slack_flow a.1 r,sub_eq_zero,stampAt,eq_comm,crossing_eq r a.2]

/-! Carry the queue invariant across any width, even when some equalities stay pinned at zero. Popping and advancing preserve every strict future constraint. -/
theorem Remains.sound (r : Remains u P K L D) (v : SoundKeys u K t Q V) :
    SoundKeys u L (t+d) (flow Q V d) V := by
  intro x l b
  have e := (r x).2 (fun s => b.ne' ((r x).1 s))
  obtain ⟨a,w⟩ := v x l (e ▸ b)
  refine ⟨a,?_⟩
  rw [e,w,flow,a,intercept_eq]

theorem Synced.next (s₀ : Synced u P K t Q V) (r : Remains u P K L (2*(d:ℤ))) :
    Synced u (laterBoth P d) L (t+d) (flow Q V d) V := by
  refine ⟨s₀.covers,s₀.rates,s₀.clocks.flow s₀.rates,r.sound s₀.sound,?_⟩
  intro x l e b
  have q := (s₀.rates.pair l).2
  have c : 0 < slackAt Q x := by
    rw [slack_flow e q] at b
    exact lt_of_le_of_lt (by positivity) (sub_pos.mp b)
  have t := s₀.complete x l e c
  suffices y : ¬(registered u P K x ∧ alarm u P K x ≤ 2*(d:ℤ)) by
    rw [(r x).2 y];exact t
  rintro ⟨a,v⟩
  obtain ⟨_,p,m⟩ := s₀.decode_key a
  rw [m] at v
  exact (above_iff q p |>.mp b).not_ge v

theorem Found.persist (v : Found u P K z r₀ D f k)
    (s₀ : Synced u P K t Q V) (c : f.1 = 2*(d:ℤ)) :
    ∃ L, Both u (laterBoth P d) L (elapseBoth f.2.1 d) ∧
      (stock u L).card + k = (stock u K).card ∧
      Synced u (laterBoth P d) L (t+d) (flow Q V d) V := by
  obtain ⟨L,y,b,r⟩ := v.after
  rw [c] at r
  exact ⟨L,y.later,b,s₀.next r⟩

theorem fixed_elapseBoth {u : X → Banks} {r : X → ℕ} (g : Fixed F u) (v : Fixed F r) :
    Fixed F (fun x => elapseBoth (u x) (r x)) :=
  (fixed_elapse g.fst v).pair (fixed_elapse g.snd v)

end NR53.Alarm
