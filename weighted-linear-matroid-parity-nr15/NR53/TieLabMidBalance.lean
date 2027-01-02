import NR53.TieLabMidQuote
import NR53.TieLabFeedShelf

/-! Keep the restored real mask separate from the new observation set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Center
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}
open Phys.Reader
variable {M : ℕ}
variable {mark : Mem Bool} {ℓ : I → Mem Bool}
  {z₀ : I → Data F}

def Seen (a : Settings) (s : State F) (mark : Mem Bool) :=
  Middle.Aware (S:=live a s) a.1.2 s.2.1.1 s.2.1.2.2 a.2.2.1 mark
    (8*a.2.1.1^2) (4*a.2.1.1^4+2)

structure Enter (a : Settings) (s : State F) (mark : Mem Bool) (N : ℕ)
    (A : Mat F a.1.1 a.1.2) (c : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) : Prop
    extends Current a A (markedCost c (marked a)) L s where
  room : Rescan.Room a s N
  light : Light s N
  depth : Feed.DepthFit s N
  positive : NeZero (width s)
  obs : Observe (selected a s) (marked a) (chosen a.1.2 mark)
  seen : Seen a s mark

def adjust (a : Settings) (mark : Mem Bool) : Settings := (a.1,a.2.1,mark,a.2.2.2)

def lower (solver : Sparse.Input F → Sparse.Stage F) (a : Settings) (s : State F)
    (mark : Mem Bool) :=
  Middle.report solver a.1.1 a.1.2 (8*a.2.1.1^2) (4*a.2.1.1^4+2) a.2.2.1 mark
    s.2.1.1 s.2.1.2.2 s.1 s.2.1.2.1

def updated (solver : Sparse.Input F → Sparse.Stage F) (a : Settings) (s : State F)
    (mark : Mem Bool) : State F :=
  (s.1,Feed.result (Feed.frame a s) (lower solver a s mark))

def shelved (solver : Sparse.Input F → Sparse.Stage F) (a : Settings) (s : State F)
    (mark : Mem Bool) :=
  Feed.station (Feed.frame a s) (lower solver a s mark)

/-! Discharge the price certificate from a closed ordinary state. -/
def Charged (solver : Sparse.Input F → Sparse.Stage F)
    (a : Settings) (s : State F) (mark : Mem Bool) (E M : ℕ) :=
  Middle.Bill solver (1/12) E a.1.1 a.1.2 (8*a.2.1.1^2) (4*a.2.1.1^4+2)
    a.2.2.1 mark s.2.1.1 s.2.1.2.2 s.1 s.2.1.2.1
    (Feed.ceiling E a.2.1.1 M) (8*logFactor M)

theorem Enter.arrival (e : Enter a s mark N A c L) (issuer : Issuer F)
    (g : Forest.Solves solver) :
    Middle.checkbook solver a.1.1 a.1.2 (8*a.2.1.1^2) (4*a.2.1.1^4+2)
      a.2.2.1 mark s.2.1.1 s.2.1.2.2 s.1 s.2.1.2.1 ∧
    Feed.Posted A (markedCost c (chosen a.1.2 mark)) L (selected a s) (live a s) s.1
      (Feed.frame a s) (lower solver a s mark) (width s) (height s) := by
  let : NeZero s.2.1.1.1.1.1.1.1 := e.positive
  exact Middle.repost e.full e.ordered e.sums e.obs e.seen issuer g

theorem Enter.charged (e : Enter a s mark N A c L) (issuer : Issuer F)
    (g : Forest.Solves solver) (k : N ≤ M) (m : 165 ≤ M) (E : ℕ) :
    Charged solver a s mark E M := by
  let : NeZero s.2.1.1.1.1.1.1.1 := e.positive
  have h := e.room.main
  exact Middle.quote (Middle.allowance e.room k m) (by omega) (by omega)
    (e.arrival issuer g).1 (e.full.reader_ready e.sums)
    (e.light.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ k) (logFactor_mono k)))
    (e.depth.trans (Nat.mul_le_mul_left _ (logFactor_mono k))) E

/-! Preserve the settled basis, reference prices and archive bounds. -/
theorem Enter.balanced (e : Enter a s mark N A c L) (issuer : Issuer F)
    (g : Forest.Solves solver) :
    let y := updated solver a s mark
    Current (adjust a mark) A (markedCost c (chosen a.1.2 mark)) L y ∧
      Rescan.Room (adjust a mark) y N ∧ Light y N ∧ Feed.DepthFit y N := by
  have o := (e.arrival issuer g).2
  obtain ⟨b,z,t,r⟩ := o.complete rfl
  have p : height (updated solver a s mark) ≤ height s := o.rows
  have m : width (updated solver a s mark) ≤ width s := o.size
  have j := e.room.span
  refine ⟨⟨e.valid.observe e.obs,b,z,t,(Nat.mul_le_mul_left 5 p).trans e.rows,e.entry⟩,
    ?_,r.trans ?_,?_⟩
  · obtain ⟨g,w,u,x,y⟩ := e.room
    unfold adjust
    constructor <;> (try dsimp only) <;> omega
  · exact (by omega : 10*width s ≤ 152*N).trans (Nat.le_mul_of_pos_right _ (logFactor_pos N))
  apply Feed.depth_convert (x:=Feed.repaired (Feed.frame a s) (lower solver a s mark)) rfl
  · exact o.size.trans (by omega)
  exact o.count.trans (by omega)

/-! Account for rebuilding the final owner dictionary. -/
set_option maxHeartbeats 800000 in

theorem Enter.postFee (e : Enter a s mark N A c L) (issuer : Issuer F)
    (g : Forest.Solves solver) (k : N ≤ M) (m : 165 ≤ M) (E : ℕ) :
    Feed.PostFee (Feed.frame a s) (lower solver a s mark) (1/12)
      (Feed.ceiling E a.2.1.1 M) := by
  have o := (e.arrival issuer g).2
  have j := o.pages.trans (Nat.le_add_right _ 2)
  have b := Middle.allowance e.room k m
  have h := e.room.main
  refine ⟨?_,(Feed.reconstruct_le
    (X:=(Feed.profile (Feed.frame a s) (lower solver a s mark)).1.1)
    (D:=(lower solver a s mark).2.2.1) b.zero o.rows o.size o.count j).trans
    (b.page (by norm_num) (by norm_num) E)⟩
  refine le_trans ?_ (b.le E)
  change (width s:ℝ) + a.1.2 + a.1.1 + 1 ≤ M
  exact_mod_cast (by omega : width s + a.1.2 + a.1.1 + 1 ≤ M)

structure Budgeted (solver : Sparse.Input F → Sparse.Stage F) (a : Settings)
    (s : State F) (mark : Mem Bool) (E M : ℕ) : Prop where
  core : Charged solver a s mark E M
  status : Feed.PostOK (Feed.frame a s) (lower solver a s mark)
  post : Feed.PostFee (Feed.frame a s) (lower solver a s mark) (1/12)
    (Feed.ceiling E a.2.1.1 M)
  delay : logFactor (lower solver a s mark).2.2.1.1 ≤ 8*logFactor M

/-! Expose the rate and the physical result of a settled observation. -/
theorem Enter.budgeted (e : Enter a s mark N A c L) (issuer : Issuer F)
    (g : Forest.Solves solver) (k : N ≤ M) (m : 165 ≤ M) (E : ℕ) :
    Budgeted solver a s mark E M := by
  have o := (e.arrival issuer g).2
  exact ⟨e.charged issuer g k m E,o.sound,e.postFee issuer g k m E,
    (Middle.allowance e.room k m).height o.pages⟩

theorem Budgeted.min (e : Budgeted solver a s mark E M) :
    1 ≤ Feed.ceiling E a.2.1.1 M := e.post.min Feed.twelfth

def ready (a : Settings) (s : State F) (mark : Mem Bool) :=
  Middle.send a.1.1 a.1.2 (8*a.2.1.1^2) (4*a.2.1.1^4+2)
    a.2.2.1 mark s.2.1.1 s.2.1.2.2 s.1 s.2.1.2.1

def settled (solver : Sparse.Input F → Sparse.Stage F) (a : Settings) (s : State F)
    (mark : Mem Bool) : Feed.Thin F × Slim.Start F :=
  (Feed.thin (updated solver a s mark),shelved solver a s mark)

/-! Form the horizon and row cap using index arithmetic. -/
abbrev Source (F : Type) := Feed.Plain F × Mem Bool

def readJob (a : Source F) :=
  ready a.1.1 (Feed.bare a.1).2 a.2

theorem fixed_ready : Fixed F (@readJob F _) := by
  have p := Fixed.var (F:=F) (X:=Source F)
  have a := p.fst.fst
  have s := p.fst.snd
  have x := s.snd
  have r := a.snd.fst.fst
  have h := (Fixed.num 8).times (r.seq (fixed_power 2))
  have g := ((Fixed.num 4).times (r.seq (fixed_power 4))).inc (.num 2)
  have j := a.snd.snd.fst.pair p.snd
  have b := x.fst.pair (x.snd.snd.pair (s.fst.pair x.snd.fst))
  exact a.fst.pair ((h.pair g).pair (j.pair b))

def amount (E M : ℕ) (z : Data F) := Feed.ceiling E z.1.2.1.1 M

/-! Derive the observation conditions from the mismatch at a restored state. -/
theorem enter (q : Current a A (markedCost c (marked a)) L s)
    (k : Rescan.Room a s N) (m : Light s N) (d : Feed.DepthFit s N)
    (v : observeNow a s = true) (u : Seen a s (fresh a s)) :
    Enter a s (fresh a s) N A c L := by
  have e : Observe (selected a s) (marked a) (chosen a.1.2 (fresh a s)) := by
    rw [Feed.adjusted v]
    exact observe_align ..
  refine ⟨q,k,m,d,?_,e,u⟩
  have t : radius a ≤ errorCount a s := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp v).2
  have g : 0 < a.2.1.1 := by
    have r := k.row
    exact Nat.pos_of_ne_zero (by intro w;rw [w] at r;simp at r)
  have y : 0 < radius a := pow_pos g _
  have j : errorCount a s ≤ 2*a.1.2 :=
    distance_bound (selected a s ∩ visible a) (marked a ∩ visible a)
  let i : Fin a.1.2 := ⟨0,by omega⟩
  obtain ⟨m,τ,_,_,h,_⟩ := q.full.shared
  have h' : width s = m := h.filed.length
  exact ⟨h'.trans_ne ((Nat.zero_le _).trans_lt ((layout τ).leg (i,false)).isLt).ne'⟩

end NR53.Branched.Rescan.Renew.Center
