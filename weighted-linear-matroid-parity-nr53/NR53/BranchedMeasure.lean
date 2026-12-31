import NR53.BranchedFloors
import NR53.BranchedWidth
import NR53.BranchedMove

/-! Negative slacks by live row from the same prefix of the stack execution. This statement also covers a live row that admits no augmentation at all. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}

def quoteAt (M : ℕ) (y : Bool × ℤ) : ℤ :=
  if y.1 then y.2 else 4*(M:ℤ)

namespace Chart
variable [Fintype H] (a : Chart A w J S (Ordinary.shift L M) z R P f m g)
include a

theorem clipped :
    Bounds A w L J S (fun i => quoteAt M
      (verdict (trials z r M) (4*M) i.val.val) - 4*(M:ℤ)) := by
  intro i l hl
  let y := verdict (trials z r M) (4*M) i.val.val
  have u : CutResult (fees R P (axis F (g i))) (4*M) y := a.capped i
  change l ≤ quoteAt M y - 4*(M:ℤ) ↔ _
  constructor
  · intro e K T t h
    by_contra! q
    let c := 2*slack w L J S K T + 4*(M:ℤ)
    have p : fees R P (axis F (g i)) c := (a.tariff_eq _ _).mpr ⟨K,T,t,h,rfl⟩
    have b := u.1.mpr ⟨c,p,by unfold c;omega⟩
    have s := (u.2 b).1.2 c p
    rw [quoteAt,ite_eq_left b] at e
    unfold c at s
    omega
  · intro t
    unfold quoteAt
    split
    next b =>
      obtain ⟨K,T,p,h,e⟩ := (a.tariff_eq _ _).mp (u.2 b).1.1
      have := t K T p h
      omega
    · omega

end Chart

theorem Ready.clipped (a : Ready A w J S (Ordinary.shift L M) z) :
    Bounds A w L J S (fun i => quoteAt M
      (verdict (trials z r M) (4*M) i.val.val) - 4*(M:ℤ)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q⟩ := a
  exact q.clipped

end

/-! Adaptively try a width by a single rectangular scan at each unit of motion. Stack retrieval and possible opening of branches are included. -/
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}

def work (z : Job F) := unitWork (plain z)

def supply (z : Job F) (M : ℕ) := supplied z.1 z.2 (planTo z.1 M)

/-! Cost of preparing a price trial and obtaining every capped response, from the actual raw stored data. -/
set_option maxHeartbeats 920000 in
theorem paid_supply (z : I → Job F) (M : I → ℕ) :
    Paid F (fun i => (z i,M i))
      (fun i => supply (z i) (M i))
      (fun i => work (z i)) := by
  let r := fun i => (z i).1
  let x := fun i => (z i).2.1.1
  let d := fun i => (z i).2.1.2
  let n := fun i => spanTree (r i)
  let a := fun i => (z i,M i)
  let y := fun i => planTo (r i) (M i)
  let f := fun i => queryAt (plain (z i)) (M i)
  let U := fun i => work (z i)
  have q := work_ready (fun i => plain (z i))
  have mx (i) : (r i).1.1 < n i := by unfold n spanTree; omega
  have ex (i) : (r i).2.2.1.1+1 < n i := by unfold n spanTree;omega
  have h : Budget U := q.budget
  have u := Paid.input (a:=a) (T:=U) (F:=F)
  have o := u.fst.fst
  have p : Paid F a y U := (o.pair u.snd).seq (paid_planTo (r:=r) q mx ex)
  have j : Paid F a f U := ((o.pair p).pair u.fst.snd.fst).seq
    (paid_feeds (r:=r) (x:=x) (d:=d) (y:=y) h (fun i => q.line i (mx i).le)
      (fun i => (box (plain (z i))).2.2))
  exact (j.fst.pair j.snd.fst).pair u.fst.snd.snd

def reports (z : Job F) (M : ℕ) :=
  verdict (trials (supply z M) z.1.1.1 M) (4*M)

theorem readyWork (z : I → Job F) :
    Square (fun i => spanTree (z i).1) (fun i => work (z i)) :=
  work_ready (fun i => plain (z i))

end

/-! Convert a bounded trial to all simultaneous integral displacements. The table records the minimum of each endpoint and the cap, and is zero off the chosen sites. -/
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

def fitTable (x : Request) (y : Plan) (s : Reports) : Locations.Limits :=
  let d := y.2.2.2.1
  let t := y.2.1.2.1
  ((x.1.1,y.2.1.1,2*y.1.1),x.2.2.2,t,fun _ => 0,d,tab (false,0) x.1.1
    (fun i => (true,quoteAt y.1.1 (s i)+2*(d (t i):ℤ))))

def measure (z : Job F) (M : ℕ) :=
  (fitTable z.1 (planTo z.1 M) (reports z M)).values

variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)

theorem mapped (s : Reports) :
    Locations.Limits.Maps (fitTable X Y s) G S (fun k => testBounds m t M w k.val)
      (fun i => quoteAt M (s i.val.val) - 4*(M:ℤ)) := by
  refine ⟨rfl,rfl,v,fun i => (b.seat i).symm,fun _ => rfl,?_⟩
  intro i
  simp only [Locations.Limits.gap,Locations.Limits.cap,fitTable,request,tab_in _ _ i.val.isLt]
  change quoteAt M _ + 2*_ - 2*(↑(2*M:ℕ):ℤ) - 2*(0+_) = _
  push_cast;ring

theorem measured (u : Ready A W J S D key)
    (h : Feasible A W D J S) (lim : G.Maxima A W D J S f) :
    (fun i : Fin (count t+1) => measure Z M i.val) = G.width S (fun i => min M (f i)) := by
  have q := u.adjust (L':=Ordinary.shift (readTree m Y.2.2.2.2) M)
    v (fun i => b.price_to (p:=p) (a:=a) v i.val)
  have j : Bounds A W (readTree m Y.2.2.2.2) J S
      (fun i => quoteAt M (reports Z M i.val.val) - 4*(M:ℤ)) := q.clipped
  rw [show readTree m Y.2.2.2.2 =
    G.move D (fun k => testBounds m t M w k.val) from b.motion _] at j
  have e := mapped (M:=M) (p:=p) (a:=a) b v (reports Z M)
  funext i
  rw [Locations.width]
  split
  next t => exact floor_min e b.fits h (b.capped v M) j (lim _ t) t
  next t =>
    by_contra l
    have a := ((Locations.Limits.rows_iff e (k:=i) (Nat.pos_of_ne_zero l)).mp le_rfl).1
    exact l (Nat.eq_zero_of_le_zero (a.trans ((b.capped v M).selected _ t).le))

end

/-! All upper limits are extracted through scalar operations and a table of bounded minima. The additional work is quadratic in the tree size plus the row count. -/
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}

theorem paid_table {x : I → Request} {y : I → Plan} {s : I → Reports}
    {n : I → ℕ} (q : Square n T) (r : ∀ i, (x i).1.1 < n i)
    (v : ∀ i, (y i).2.1.1 < n i) :
    Paid F (fun i => (x i,y i,s i)) (fun i => (fitTable (x i) (y i) (s i)).values) T := by
  let a := fun i => (x i,y i,s i)
  let X := Request × Plan × Reports
  have w := Fixed.var (F:=F) (X:=X)
  have u := Fixed.var (F:=F) (X:=X × ℕ)
  have b := u.fst.snd.fst
  have p := u.fst.snd.snd.get u.snd
  have m := ((Fixed.num 4).scale b.fst.fst.asInt)
  have e := p.fst.branch p.snd m
  have o := b.snd.fst.snd.fst.get u.snd
  have d := (Fixed.num 2).scale (b.snd.snd.snd.fst.get o).asInt
  have t := w.fst.fst.fst.payTab ((Fixed.bit false).pair (.int 0))
    ((Fixed.bit true).pair (e.plus d)) a q.budget (fun i => q.line i (r i).le)
  have l := w.snd.fst
  have g := l.snd.fst
  have k := w.fst.fst.fst.pair (g.fst.pair ((Fixed.num 2).times l.fst.fst))
  have z : Paid F a (fun i => fitTable (x i) (y i) (s i)) T :=
    (k.paid a q.budget).pair ((w.fst.snd.snd.snd.paid a q.budget).pair
      ((g.snd.fst.paid a q.budget).pair (((Fixed.int 0).empty.paid a q.budget).pair
        ((l.snd.snd.snd.fst.paid a q.budget).pair t))))
  exact z.seq (Locations.Limits.cost _ q.budget (fun i => q.rect i (v i).le (r i)))

theorem plan_small (z : Job F) (M : ℕ) :
    (planTo z.1 M).2.1.1 < spanTree z.1 := by
  change count z.1.2.2.1 + 1 < _
  have := count_le z.1.2.2.1
  unfold spanTree;omega

theorem paid_capPlan (z : I → Job F) (M : I → ℕ) :
    Paid F (fun i => (z i,M i)) (fun i => planTo (z i).1 (M i))
      (fun i => work (z i)) :=
  (Paid.input.fst.fst.pair Paid.input.snd).seq
    (paid_planTo (r:=fun i => (z i).1) (readyWork z)
      (fun i => by unfold spanTree;omega) (fun i => by unfold spanTree;omega))

end

/-! One width search for all four rules. In rule 3 the stopping width is the largest actual selected displacement. Otherwise it is the first critical width. -/
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

def test (y : Plan) (l : Mem ℕ) :=
  if y.1.2 then
    NR53.flagged y.2.1.1 (fun i => y.2.2.1 i && !(decide (l i < y.1.1)))
  else !(NR53.flagged y.2.1.1 (fun i => y.2.2.1 i && decide (l i < y.1.1)))

def attempt (z : Job F) (M : ℕ) := test (planTo z.1 M) (measure z M)

def extent (z : Job F) :=
  Bisect.boundary (Doubling.bad (attempt z) (limitOf (plain z)+1)) (limitOf (plain z)+1) - 1

structure Bounded (z : Job F) : Prop where
  pos : 0 < extent z
  upper : extent z ≤ limitOf (plain z)
  iff : ∀ M, attempt z M = true ↔ M ≤ extent z

def Extreme (G : Locations m t.1 (count t+1)) (S : Selection m)
    (f : Fin (count t+1) → ℕ) (k : Fin (count t+1)) :=
  k ∈ G.pick S ∧
    (if (G.nodes S).special S.card then ∀ j ∈ G.pick S, f j ≤ f k
     else ∀ j ∈ G.pick S, f k ≤ f j)

variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree m t) key)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include u h lim

theorem attempt_iff {k} (e : Extreme G S f k) :
    attempt Z M = true ↔ M ≤ f k := by
  have c : Y.1.2 = true ↔ (G.nodes S).special S.card := b.special v
  have l (i : Fin (count t+1)) : Y.2.2.1 i.val = true ↔ i ∈ G.pick S := b.pick_eq v i
  have q (i : Fin (count t+1)) (p : Y.2.2.1 i.val = true) :
      M ≤ measure Z M i.val ↔ M ≤ f i := by
    have z := congrFun (measured (M:=M) b v u h lim) i
    simp only [Locations.width,ite_eq_left ((l i).mp p)] at z
    rw [z,le_min_iff,and_iff_right le_rfl]
  change test Y (measure Z M) = true ↔ _
  unfold test
  rw [show Y.2.1.1 = Forest.count t+1 from rfl,show Y.1.1 = M from rfl]
  obtain ⟨y,t⟩ := e
  by_cases s : (G.nodes S).special S.card
  · rw [ite_eq_left (c.mpr s),NR53.flagged_iff]
    rw [ite_eq_left s] at t
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]
    exact ⟨fun ⟨i,h,p,a⟩ => ((q ⟨i,h⟩ p).mp a).trans (t _ ((l _).mp p)),
      fun a => ⟨k.val,k.isLt,(l _).mpr y,(q k ((l _).mpr y)).mpr a⟩⟩
  · rw [ite_eq_right (mt c.mp s),Bool.not_eq_true',← Bool.not_eq_true,NR53.flagged_iff]
    rw [ite_eq_right s] at t
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · exact fun a => (q _ ((l _).mpr y)).mp (le_of_not_gt
        (fun g => a ⟨k.val,k.isLt,(l _).mpr y,g⟩))
    · rintro a ⟨i,h,p,r⟩
      exact (not_lt.mpr ((q ⟨i,h⟩ p).mpr (a.trans (t _ ((l _).mp p))))) r

theorem bounded : Bounded Z ∧ ∃ k, Extreme G S f k ∧ extent Z = f k := by
  have z : ∃ k, Extreme G S f k := by
    by_cases e : (G.nodes S).special S.card
    · obtain ⟨k,q,r⟩ := exists_max_image (G.pick S) f (Sites.nonempty b.reduced)
      exact ⟨k,q,by rw [ite_eq_left e];exact r⟩
    · obtain ⟨k,q,_,r⟩ := lim.minimum b.reduced
      exact ⟨k,q,by rw [ite_eq_right e];exact r⟩
  obtain ⟨k,e⟩ := z
  have c : ∀ M, attempt Z M = true ↔ M ≤ f k := fun _ => attempt_iff b v u h lim e
  have y : f k ≤ limitOf (plain Z) := (lim k e.1).cap
  have t : extent Z = f k := Doubling.last c (Nat.lt_succ_of_le y)
  exact ⟨⟨by rw [t];exact (lim k e.1).pos,by rw [t];exact y,by rw [t];exact c⟩,k,e,t⟩

end

end NR53.Branched
