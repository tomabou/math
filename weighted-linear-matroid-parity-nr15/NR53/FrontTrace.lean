import NR53.FrontSpec

/-! The maximum of the negative times gives an earliest contacted
group. The new direction's own group is included separately. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution}
  {x : Data F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n} {t : ℕ}

namespace Inspect
variable (b : Inspect E x a t s i)

section

include b
local notation "Z" => task x a t i
local notation "J" => R.inserted s i

theorem found : existsHit Z (info Z) = true ↔ R.conflict s.rooms J i := by
  change (decide (best Z < size Z) && collides Z (best Z)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,h⟩
    let j : Fin n := ⟨_,e.trans_le b.size_le⟩
    exact ⟨j,(b.collide_iff j).mp h⟩
  · rintro ⟨j,h,u⟩
    have w := b.within h
    have m := (largest_spec (collides Z) (priority Z) _ j.val w ((b.collide_iff j).mpr ⟨h,u⟩)).1
    exact ⟨(largest_bound _ _ _).elim id (by intro e; rw [best,e]; omega),m⟩

theorem best_spec (h : R.conflict s.rooms J i) :
    ∃ j : Fin n, best Z = j.val ∧ j.val < size Z ∧ (J).sees D i j ∧
      R.label s.rooms j ≠ R.label s.rooms i ∧
      ∀ l : Fin n, (J).sees D i l → R.label s.rooms l ≠ R.label s.rooms i →
        (s.rooms (R.ofAxis j)).time ≤ (s.rooms (R.ofAxis l)).time := by
  have v := b.found.mpr h
  change (decide (best Z < size Z) && collides Z (best Z)) = true at v
  rw [Bool.and_eq_true,decide_eq_true_eq] at v
  let j : Fin n := ⟨_,v.1.trans_le b.size_le⟩
  obtain ⟨e,q⟩ := (b.collide_iff j).mp v.2
  refine ⟨j,rfl,v.1,e,q,?_⟩
  intro l g y
  have p : priority Z l.val ≤ priority Z j.val :=
    (largest_spec _ _ _ _ (b.within g) ((b.collide_iff l).mpr ⟨g,y⟩)).2
  rw [priority,priority,b.time_eq,b.time_eq] at p
  omega

theorem chosen :
    ∃ k : Fin n, choose Z (info Z) = k.val ∧ R.validKeep s i (R.ofAxis k) := by
  suffices ∃ k : Fin n, choose Z (info Z) = k.val ∧
      hit s.rooms (R.collect s.rooms J i) (R.ofAxis k) ∧
      (s.rooms (R.ofAxis k)).time ≤ (s.rooms (R.ofAxis i)).time ∧
      ∀ l : Fin n, (J).sees D i l → R.label s.rooms l ≠ R.label s.rooms i →
        (s.rooms (R.ofAxis k)).time ≤ (s.rooms (R.ofAxis l)).time by
    obtain ⟨k,h,q,e,m⟩ := this
    refine ⟨k,h,q,?_⟩
    intro l v
    rcases v with a|⟨j,y,d⟩
    · rw [b.state.board.pin_eq (l := R.ofAxis i) a]; exact e
    · rw [b.state.board.pin_eq (l := R.ofAxis j) d]
      by_cases p : R.label s.rooms j = R.label s.rooms i
      · rw [b.state.board.pin_eq (k := R.ofAxis j) (l := R.ofAxis i) p]; exact e
      · exact m _ y p
  by_cases h : R.conflict s.rooms J i
  · obtain ⟨j,r,_,w,_,m⟩ := b.best_spec h
    have v : (info Z).1 = j.val := r
    rw [choose,ite_eq_left (b.found.mpr h),v,show point Z = i.val from rfl,
      b.time_eq,b.time_eq]
    split
    next p => exact ⟨j,rfl,collect_hit w,p.le,m⟩
    next p => exact ⟨i,rfl,collect_self,le_rfl,
      fun l a e => (le_of_not_gt p).trans (m l a e)⟩
  · rw [choose,ite_eq_right (mt b.found.mp h)]
    exact ⟨i,rfl,collect_self,le_rfl,fun l a e => (h ⟨l,a,e⟩).elim⟩

end

/-! Bucket flags mark exactly the parts in the current merge. -/
section

include b
local notation "Z" => task x a t i
local notation "J" => R.inserted s i

theorem marked (j : Fin n) : ¬(info Z).2.1 (key Z j.val) = 0 ↔
    ∃ l : Fin n, (J).sees D i l ∧ R.label s.rooms l ≠ R.label s.rooms i ∧
      R.label s.rooms j = R.label s.rooms l := by
  change bucket (key Z) (collides Z) (size Z) (key Z j.val) ≠ 0 ↔ _
  rw [bucket_iff]
  constructor
  · rintro ⟨l,y,c,d⟩
    let k : Fin n := ⟨l,y.trans_le b.size_le⟩
    obtain ⟨a,v⟩ := (b.collide_iff k).mp c
    exact ⟨k,a,v,Fin.ext ((b.key_eq j).symm.trans (d.symm.trans (b.key_eq k)))⟩
  · rintro ⟨l,a,v,q⟩
    refine ⟨_,b.within a,(b.collide_iff l).mpr ⟨a,v⟩,?_⟩
    rw [b.key_eq,b.key_eq,q]

theorem member_iff (j : Fin n) : member Z (info Z) j.val = true ↔
    R.conflict s.rooms J i ∧ hit s.rooms (R.collect s.rooms J i) (R.ofAxis j) := by
  rw [member,Bool.and_eq_true,b.found,Bool.or_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',decide_eq_false_iff_not,b.marked,show point Z = i.val from rfl,
      b.key_eq,b.key_eq,Fin.val_inj]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (q|⟨l,y,_,e⟩)
    · exact Or.inl q
    · exact Or.inr ⟨l,y,e⟩
  · rintro (q|⟨l,y,e⟩)
    · exact Or.inl q
    · by_cases v : R.label s.rooms l = R.label s.rooms i
      · exact Or.inl (e.trans v)
      · exact Or.inr ⟨l,y,v,e⟩

theorem combined {k : Fin n} (u : choose Z (info Z) = k.val) (j : Fin n) :
    Matches x (combine Z (info Z) j.val) (R.united s i (R.ofAxis k) (R.ofAxis j)) := by
  have v := b.present.get b.data k
  have w := b.present.get b.data j
  simp only [combine,u,united,weld]
  by_cases g : R.conflict s.rooms J i
  · rw [ite_eq_left g,merge]
    by_cases h : hit s.rooms (R.collect s.rooms J i) (R.ofAxis j)
    · rw [ite_eq_left ((b.member_iff j).mpr ⟨g,h⟩),ite_eq_left h]
      exact ⟨v.pin,v.time,iff_of_true rfl trivial,v.line⟩
    · rw [ite_eq_right (fun e => h ((b.member_iff j).mp e).2),ite_eq_right h]
      exact w
  · rw [ite_eq_right (fun e => g ((b.member_iff j).mp e).1),ite_eq_right g]
    exact w

end

end Inspect

/-! The same first-contact update is used at initialization and
after every successful posting. -/
section

omit [Fintype U] in
theorem Caught.fire {r : Fin n → F} {hits : Mem ℕ} {p : H → Fin n}
    (u : Caught R r hits p) {v : ℕ × ℕ × F} (e : 0 < t)
    (q : ∀ i : Fin n, (if t = 1 then x.2.2.2 i.val else row x v i.val) = r i)
    {M : Table F H (Fin n)} {h : H} {c : Card F} (m : Matches x c (M h)) :
    Matches x (light x hits t v (R.hub h).val c) (R.fire M r p t h) := by
  by_cases a : (M h).live
  · have b : c.1.2.1 ≠ 0 := m.time.symm ▸ Nat.ne_of_gt a
    rw [light,ite_eq_right b,Board.stays a]; exact m
  have b : c.1.2.1 = 0 := m.time.trans (Nat.eq_zero_of_not_pos a)
  rw [light,ite_eq_left b]
  by_cases g : R.Hits r h
  · rw [ite_eq_right ((u.found h).mpr g),Board.born (show R.ignites M r h from ⟨a,g⟩)]
    let w := if t = 1 then !(decide (x.2.2.2 (R.hub h).val = 0))
      else !(decide (row x v (R.hub h).val = 0))
    have y : w = true ↔ r (R.hub h) ≠ 0 := by
      rw [← q]; unfold w; split <;> rw [Bool.not_eq_true',decide_eq_false_iff_not]
    refine ⟨?_,rfl,y,?_⟩
    · change (if w then (R.hub h).val else hits (R.hub h).val - 1) = (p h).val
      by_cases l : r (R.hub h) = 0
      · rw [ite_eq_right (fun v => (y.mp v) l),u.other h g l,Nat.add_sub_cancel]
      · rw [ite_eq_left (y.mpr l),u.prefer h l]
    · intro j
      simp only [read,ite_eq_right e.ne']
      exact q j
  · rw [ite_eq_left (not_ne_iff.mp (mt (u.found h).mp g)),Hubs.fire,
        ite_eq_right (fun v => g v.2)]
    exact m

namespace Inspect
variable (b : Inspect E x a t s i)
include b
local notation "Z" => task x a t i
local notation "J" => R.inserted s i

theorem caught : ∃ p, Caught R (contact D J i) (info Z).2.2 p :=
  catch_hits b.data _ (signal Z) _ b.size_le b.signal_eq (fun _ => b.reaches)

theorem recolored {k : Fin n} {p : H → Fin n} (u : choose Z (info Z) = k.val)
    (v : Caught R (contact D J i) (info Z).2.2 p) (j : Fin n) :
    Matches x (recolor Z (info Z) j.val)
      ((R.action s t i (R.ofAxis k) p).rooms (R.ofAxis j)) := by
  change Matches x (light x _ t (origin Z) (x.2.1 j.val) _) _
  rw [b.data.hub]
  refine v.fire (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.time) ?_ (b.combined u j)
  intro l
  rw [ite_eq_right (ne_of_gt b.time)]
  exact b.signal_eq l

end Inspect

end

/-! Initial representation, including parts with no row indices. -/
section

omit [DecidableEq F] in
theorem undo_fire {r : Fin n → F} {M : Table F H (Fin n)} {p : H → Fin n}
    (b : Board E M) (u : R.Picks r p) {k l : H}
    (q : R.fire M r p t k = R.fire M r p t l) : M k = M l := by
  apply b.eq
  rw [← b.same_head u t k,← b.same_head u t l,leader,leader,q]

theorem initial (d : InputOK R x) (E : R.Resolution) :
    ∃ s, Presents R x (setup x) s ∧ Stable E (small n x.1.2) s 2 := by
  obtain ⟨p,v⟩ := catch_hits d D.c x.2.2.2 x.1.1 d.length.le d.input
    (fun j _ => by rw [d.length]; exact j.isLt)
  obtain ⟨q,w⟩ := d.mono
  refine ⟨_,?_,initial_stable E d.color w v.toPicks⟩
  have m (i : Fin n) :
      Matches x ((setup x).2.2 i.val) ((R.startAt p).rooms (R.ofAxis i)) := by
    have j : i.val < x.1.1 := by rw [d.length]; exact i.isLt
    simp only [setup,tab_in _ _ j,d.hub i]
    refine v.fire (M := R.blank) Nat.zero_lt_one d.input ?_
    exact ⟨rfl,rfl,by simp [zeroCard,blank],fun _ => rfl⟩
  refine ⟨⟨fun _ => by exact iff_of_false Bool.false_ne_true id,
    fun _ h => False.elim h⟩,fun i _ => m i,?_⟩
  intro h
  rcases bucket_good x.2.1 (fun _ => true) x.1.2 (R.hub h).val with
      ⟨e,g⟩|⟨l,u,_,a,y⟩
  · left
    refine ⟨e,⟨?_,?_⟩,?_⟩
    · intro l o
      have z := undo_fire (empty_board E) v.toPicks o
      apply Function.LeftInverse.injective R.own
      exact congrArg Cell.pin z
    · intro i a j
      exact g i j rfl (by rw [d.hub,a])
    · have e := m (R.hub h)
      rw [R.own] at e
      exact e
  · right
    let i : Fin n := ⟨l,u.trans_le d.bound⟩
    have o : R.ofAxis i = h :=
      Function.LeftInverse.injective R.own (Fin.ext ((d.hub i).symm.trans a))
    exact ⟨i,u,y,congrArg _ o⟩

end

/-! Unlinked parts contain no row. During a short (row-only)
inspection such a part can join a merger only as the initiating part. -/
section

def joins (R : Hubs D H) (s : State F H (Fin n)) (i : Fin n) (h : H) :=
  R.conflict s.rooms (R.inserted s i) i ∧
    hit s.rooms (R.collect s.rooms (R.inserted s i) i) h

def redirect (R : Hubs D H) (x : Data F) (s : State F H (Fin n)) (i : Fin n) (h : H) :=
  if i.val < x.1.2 then joins R s i h else
    R.conflict s.rooms (R.inserted s i) i ∧ R.ofAxis i = h

namespace Inspect
variable (b : Inspect E x a t s i) {h k : H} {p : H → Fin n}
include b
local notation "Z" => task x a t i
local notation "J" => R.inserted s i

omit [DecidableEq F] in
theorem not_joining (l : LocalOnly R x s.rooms h) (e : ¬redirect R x s i h) :
    ¬ joins R s i h := by
  rw [redirect] at e
  split at e
  · exact e
  next u =>
    rintro ⟨g,q|⟨j,v,w⟩⟩
    · exact e ⟨g,l.1 _ (b.state.board.pin_eq q.symm)⟩
    · exact l.2 j (l.1 _ (b.state.board.pin_eq w.symm))
        (small_mem.mp (b.state.sees_small (mt small_mem.mp u) v))

omit [DecidableEq F] in
theorem alone_after (l : LocalOnly R x s.rooms h) (e : ¬redirect R x s i h)
    (u : R.validKeep s i k) (v : R.validFirst s i p) :
    LocalOnly R x (R.action s t i k p).rooms h := by
  have y := b.not_joining l e
  refine ⟨?_,l.2⟩
  intro a d
  apply l.1
  have w : Board E (R.united s i k) :=
    ((b.state.active b.next).welded (Or.inl rfl) u).board
  have m := undo_fire w v (t := t) (k := a) (l := h) d
  unfold united weld at m
  split at m
  next z =>
    have f : ¬hit s.rooms (R.collect s.rooms J i) h := fun q => y ⟨z,q⟩
    rw [merge,merge,ite_eq_right f] at m
    split at m
    · have q := congrArg Cell.pin m
      change (s.rooms k).pin = (s.rooms h).pin at q
      apply False.elim
      apply f
      rw [hit,← q]
      exact u.1
    · exact m
  · exact m

omit [DecidableEq F] in
theorem unchanged (l : LocalOnly R x s.rooms h) (e : ¬redirect R x s i h)
    (g : ¬ i.val < x.1.2) (k : H) (p : H → Fin n) :
    (R.action s t i k p).rooms h = s.rooms h := by
  have a : ¬ R.Hits (contact D J i) h := by
    rintro ⟨j,q,r⟩
    exact l.2 _ q (small_mem.mp (b.state.first_small (mt small_mem.mp g) r))
  change R.fire (R.united s i k) (contact D J i) p t h = _
  rw [Hubs.fire,ite_eq_right (fun q => a q.2),united,weld]
  split
  next z => exact ite_eq_right (fun q => b.not_joining l e ⟨z,q⟩)
  · rfl

theorem member_hub (h : H) :
    member Z (info Z) (R.hub h).val = true ↔ joins R s i h := by
  rw [b.member_iff,R.own]; rfl

end Inspect

end

/-! A long scan can rewrite every hub pointer. A short scan
writes only the initiating hub and redirects it to an actual row. -/
namespace Inspect
variable (b : Inspect E x a t s i) {h : H} {k : Fin n} {p : H → Fin n}

include b
local notation "Z" => task x a t i
local notation "J" => R.inserted s i
local notation "N" => State.rooms (R.action s t i (R.ofAxis k) p)
local notation "A" => write Z (info Z)

omit [DecidableEq F] in
theorem agree (u : R.validKeep s i (R.ofAxis k)) (v : R.validFirst s i p)
    {h l : H} (e : R.united s i (R.ofAxis k) h = R.united s i (R.ofAxis k) l) :
    N h = N l := by
  have w : Board E (R.united s i (R.ofAxis k)) :=
    ((b.state.active b.next).welded (Or.inl rfl) u).board
  apply (b.state.after (.take b.next _ _ u v)).board.eq
  let M := R.united s i (R.ofAxis k)
  change R.leader (R.fire M (contact D J i) p t) h = R.leader (R.fire M (contact D J i) p t) l
  rw [w.same_head v,w.same_head v,leader,leader]
  exact congrArg R.ofAxis (congrArg Cell.pin e)

theorem pointer (h : H) : (A).2.1 (R.hub h).val =
    if i.val < x.1.2 then moveLink Z (info Z) (R.hub h).val
    else if existsHit Z (info Z) then
      store a.2.1 (R.hub (R.ofAxis i)).val (best Z+1) (R.hub h).val
    else a.2.1 (R.hub h).val := by
  change pointers Z (info Z) _ = _
  change (if i.val < x.1.2 then paint a.2.1 (moveLink Z (info Z)) (size Z)
    else if existsHit Z (info Z) then store a.2.1 (x.2.1 i.val) (best Z+1)
    else a.2.1) (R.hub h).val = _
  rw [b.data.hub]
  split
  next p =>
    rw [paint_apply]
    apply ite_eq_left
    change (R.hub h).val < if i.val < x.1.2 then x.1.1 else x.1.2
    rw [ite_eq_left p,b.data.length]; exact (R.hub h).isLt
  · split <;> rfl

theorem new_pointer (u : R.validKeep s i (R.ofAxis k)) (v : R.validFirst s i p)
    (d : redirect R x s i h) : Routes R x A N h := by
  right
  rw [redirect] at d
  split at d
  next a =>
    refine ⟨i,a,?_,b.agree u v ?_⟩
    · rw [b.pointer,ite_eq_left a,moveLink,ite_eq_left ((b.member_hub h).mpr d)]; rfl
    · rw [united,weld,ite_eq_left d.1,merge,merge,ite_eq_left collect_self,
          ite_eq_left d.2]
  next a =>
    obtain ⟨g,rfl⟩ := d
    obtain ⟨j,e,m,r,_⟩ := b.best_spec g
    refine ⟨j,?_,?_,b.agree u v (b.state.board.weld_hit r _).symm⟩
    · change j.val < if i.val < x.1.2 then x.1.1 else x.1.2 at m
      rwa [ite_eq_right a] at m
    · rw [b.pointer,ite_eq_right a,ite_eq_left (b.found.mpr g),store_same,e]

theorem kept_pointer (d : ¬redirect R x s i h) :
    (A).2.1 (R.hub h).val = a.2.1 (R.hub h).val := by
  rw [b.pointer]
  rw [redirect] at d
  split at d
  next u =>
    rw [ite_eq_left u,moveLink,ite_eq_right (mt (b.member_hub _).mp d)]
  next u =>
    rw [ite_eq_right u]
    split
    next q =>
      apply store_other
      intro e
      exact d ⟨b.found.mp q,Function.LeftInverse.injective R.own (Fin.ext e.symm)⟩
    · rfl

end Inspect

/-! Forward simulation for one loop iteration. -/
section

namespace Inspect
variable (b : Inspect E x a t s i) {h : H} {k : Fin n} {p : H → Fin n}
include b
local notation "Z" => task x a t i
local notation "J" => R.inserted s i
local notation "N" => State.rooms (R.action s t i (R.ofAxis k) p)
local notation "A" => write Z (info Z)

theorem cell_written (u : choose Z (info Z) = k.val)
    (v : Caught R (contact D J i) (info Z).2.2 p)
    (j : Fin n) (w : j.val < size Z) :
    Matches x ((A).2.2 j.val) (N (R.ofAxis j)) := by
  change Matches x (paint a.2.2 (recolor Z (info Z)) (size Z) j.val) _
  rw [paint_apply,ite_eq_left w]
  exact b.recolored u v j

theorem write_ok (m : choose Z (info Z) = k.val) (u : R.validKeep s i (R.ofAxis k))
    (v : Caught R (contact D J i) (info Z).2.2 p) :
    Presents R x A (R.action s t i (R.ofAxis k) p) := by
  refine ⟨b.stored,?_,?_⟩
  · intro j q
    apply b.cell_written m v
    change j.val < if i.val < x.1.2 then x.1.1 else x.1.2
    split
    · rw [b.data.length]; exact j.isLt
    · exact q
  intro h
  by_cases d : redirect R x s i h
  · exact b.new_pointer u v.toPicks d
  rcases b.present.links h with ⟨e,l,y⟩|⟨j,w,e,y⟩
  · left
    refine ⟨(b.kept_pointer d).trans e,b.alone_after l d u v.toPicks,?_⟩
    by_cases z : i.val < x.1.2
    · have q := b.cell_written m v (R.hub h) (by
        change (R.hub h).val < if i.val < x.1.2 then x.1.1 else x.1.2
        rw [ite_eq_left z,b.data.length]; exact (R.hub h).isLt)
      rw [R.own] at q
      exact q
    · have q : ¬ (R.hub h).val < size Z := by
        change ¬ (R.hub h).val < if i.val < x.1.2 then x.1.1 else x.1.2
        rw [ite_eq_right z]
        exact l.2 _ (R.own _)
      change Matches x (paint a.2.2 (recolor Z (info Z)) (size Z) (R.hub h).val) (N h)
      rw [paint_apply,ite_eq_right q,b.unchanged l d z]
      exact y
  · exact Or.inr ⟨j,w,(b.kept_pointer d).trans e,
      (b.state.grows (.take b.next _ _ u v.toPicks)).coarse _ _ y⟩

end Inspect

theorem simulation (d : InputOK R x) (y : Presents R x a s)
    (w : Stable E (small n x.1.2) s t) (l : 2 ≤ t) (i : Fin n) :
    ∃ s', R.Visit s t i s' ∧ Presents R x (visit (task x a t i)) s' := by
  change ∃ s', R.Visit s t i s' ∧ Presents R x
    (if eligible x a i.val then write (task x a t i) (info (task x a t i)) else a) s'
  split
  next h =>
    have b : Inspect E x a t s i := ⟨d,y,w,(permitted d y _).mp h,l⟩
    obtain ⟨k,m,u⟩ := b.chosen
    obtain ⟨p,v⟩ := b.caught
    exact ⟨_,.take b.next _ _ u v.toPicks,b.write_ok m u v⟩
  next h => exact ⟨_,.skip (mt (permitted d y _).mpr h),y⟩

end

/-! A cyclic scan covers every coordinate in each consecutive
interval of length n. The proof trajectory is auxiliary. All raw
arrays come from the deterministic program, including when n = 0. -/
theorem small_card {m : ℕ} (u : m ≤ n) : (small n m).card = m := by
  refine Eq.trans ?_ (card_range m)
  apply card_bij (fun i _ => i.val)
  · exact fun _ h => mem_range.mpr (small_mem.mp h)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i h
    have y := mem_range.mp h
    exact ⟨⟨i,y.trans_le u⟩,small_mem.mpr y,rfl⟩

def cycleAt (e : 0 < n) (t : ℕ) : Fin n := ⟨_,Nat.mod_lt t e⟩

theorem cover (e : 0 < n) (a : ℕ) (i : Fin n) : ∃ k < n, cycleAt e (a+k) = i := by
  have u := Nat.mod_lt a e
  by_cases y : a%n ≤ i.val
  · let k := i.val-a%n
    have m : k < n := by unfold k; omega
    refine ⟨k,m,Fin.ext ?_⟩
    change (a+k)%n = i.val
    rw [Nat.add_mod,Nat.mod_eq_of_lt m,show a%n+k = i.val by unfold k; omega,
      Nat.mod_eq_of_lt i.isLt]
  · let k := n + i.val - a%n
    have m : k < n := by unfold k; omega
    refine ⟨k,m,Fin.ext ?_⟩
    change (a+k)%n = i.val
    rw [Nat.add_mod,Nat.mod_eq_of_lt m,show a%n+k = i.val+n by unfold k; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem trajectory (d : InputOK R x) (E : R.Resolution) (e : 0 < n) :
    ∃ s, History E (small n x.1.2) s (cycleAt e) ∧
      ∀ m, Presents R x (course x m) (s m) := by
  let A := fun m => {s : State F H (Fin n) //
    Presents R x (course x m) s ∧ Stable E (small n x.1.2) s (2+m)}
  obtain ⟨s,y,w⟩ := initial d E
  let a : A 0 := ⟨s,y,w⟩
  have b (t : ℕ) (s : A t) :
      ∃ r : A (t+1), R.Visit s.val (2+t) (cycleAt e t) r.val := by
    obtain ⟨r,h,u⟩ := simulation d s.property.1 s.property.2 (Nat.le_add_right _ _)
      (cycleAt e t)
    refine ⟨⟨r,?_,s.property.2.after h⟩,h⟩
    change Presents R x (visit ((x,course x t),2+t,t%x.1.1)) r
    rw [d.length]
    exact u
  choose step h using b
  let path := Nat.rec (motive := A) a step
  exact ⟨fun t => (path t).val,⟨w,fun t => h t (path t)⟩,fun t => (path t).property.1⟩

theorem sealed_scan (d : InputOK R x) (E : R.Resolution) :
    ∃ s, Presents R x (scanAll x) s ∧ Sealed E s.rooms s.list := by
  by_cases e : 0 < n
  · obtain ⟨s,h,p⟩ := trajectory d E e
    have u := h.sealed_result (cover e)
    have z : duration n (small n x.1.2).card = count x := by
      rw [duration,count,small_card d.bound,d.length]
    rw [z] at u
    exact ⟨_,p _,u⟩
  · obtain ⟨s,y,w⟩ := initial d E
    have z : count x = 0 := by simp [count,d.length,Nat.eq_zero_of_not_pos e]
    rw [scanAll,z]
    exact ⟨s,y,w.end_test (fun i => (e (lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim)⟩

end NR53.Front
