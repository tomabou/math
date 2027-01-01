import FastLDMI.Audit.PrivateBatch.Log
import FastLDMI.Audit.CellOrigin.Summit
import FastLDMI.Execution.Subcall.PaidSearch
import FastLDMI.Audit.PrivateBatch.Respond
import FastLDMI.Audit.PrivateBatch.Compiled
import FastLDMI.Audit.PrivateBatch.Whole
import FastLDMI.Execution.Subcall.PaidTokens

/-! # Strict positivity of the individual replacement steps -/

open LDMI Matrix
namespace FastLDMI.Audit.PrivateBatch
open CellOrigin CellOrigin.Isolated Arbor Unroll Tier Tier.Install Replay Polar
noncomputable section

variable {V K A B : Type} [DecidableEq V] [Field K] {k : ℕ}

open Subcalls
namespace Strict

def valid (q : Trace A) := Live (q.items.map item)

theorem valid.follow {q : Trace A} {f : A → Trace B}
    (a : valid q) (b : ∀ z, valid (f z)) : valid (q >>= f) := by
  change Live ((q.items ++ [Piece.single .jump] ++ (f q.val).items).map item)
  rw [List.map_append,List.map_append]
  exact ((Live.append a (live_units [.jump])).append (b _))

theorem paid_expr {p : Pulse A} (e : 0 < p.time) : valid (Isolated.paid p) :=
  live_eval e

theorem scalar_expr (p : Steps.Evaluation A) : valid (scalar p) := by
  change Live ((p.events.map Piece.single).map item)
  rw [List.map_map]
  exact live_units p.events

theorem ref_pos (x : A) : 0 < (Pulse.ref x).time := Nat.zero_lt_one

theorem pair_pos (p : A × B) : 0 < (Pulse.fst p).time := Nat.succ_pos _
theorem tail_pos (p : A × B) : 0 < (Pulse.snd p).time := Nat.succ_pos _
theorem join_pos (x : A) (y : B) : 0 < (Pulse.join x y).time := Nat.succ_pos _
theorem vector_pos (l : List A) : 0 < (Pulse.vector l).time := by
  rw [Pulse.vector_time]
  exact Nat.add_pos_left (Nat.succ_pos _) _

theorem loop_pos (x : A) (p : Fin k → A → Pulse A) (t : ℕ) (h : t ≤ k) :
    0 < (Pulse.steps x p t h).time := by
  cases t <;> rw [Pulse.steps] <;> exact ServiceTime.bind_pos _ _

omit [DecidableEq V] in
theorem table_pos (d : Axis V) (p : V → Pulse A) : 0 < (Pulse.tab d p).time :=
  Nat.add_pos_left (Nat.succ_pos _) _

theorem bits_pos (d : Axis V) (p : V → Pulse Bool) : 0 < (Pulse.mask d p).time :=
  Nat.add_pos_left (Nat.succ_pos _) _

theorem replay (v : Axis V) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (a : Fin k → Action V K) (y : List (Event V K)) (A : Matrix V V K) :
    valid (Isolated.replay v T s Y a y A) := by
  unfold Isolated.replay privateRun
  apply valid.follow
  · apply paid_expr
    exact ref_pos _
  intro b
  apply valid.follow (scalar_expr _); intro C
  apply valid.follow
  · apply paid_expr
    exact ServiceTime.bind_pos _ _
  intro t
  apply valid.follow
  · apply paid_expr
    exact loop_pos _ _ _ _
  intro z
  apply valid.follow (scalar_expr _); intro Z
  exact paid_expr (join_pos _ _)

open Fold Conjugate
variable [DecidableEq K]

theorem update (v : Axis V) (M : ℕ) (T : MM.Kernels) (s : Fin k → Event V K)
    (Y : Stripe V K) (D : Finset V) (x : List (Event V K)) (A : Matrix V V K)
    (p : Prefer.Packet V K k) :
    valid (Isolated.update v M T s Y D x A p) := by
  unfold Isolated.update
  apply valid.follow
  · apply paid_expr
    exact ref_pos _
  intro y
  apply valid.follow
  · apply paid_expr
    exact ref_pos _
  intro a
  apply valid.follow
  · apply paid_expr
    exact ServiceTime.bind_pos _ _
  intro B
  exact replay _ _ _ _ _ _ _

theorem launch (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (s : Fin k → Event V K) (x : List (Event V K)) (y : Stripe V K) (p : V → V)
    (A B : Matrix V V K) (D : Finset V) (L : Matrix V V K) :
    valid (Isolated.launch v M T pos s x y p A B D L) := by
  unfold Isolated.launch
  apply valid.follow
  · apply paid_expr
    exact verified_pos _ _ _
  intro e
  apply valid.follow
  · apply paid_expr
    exact ServiceTime.bind_pos _ _
  intro b
  apply valid.follow
  · apply paid_expr
    exact ServiceTime.bind_pos _ _
  intro W
  apply valid.follow
  · apply paid_expr
    exact ref_pos _
  intro Y
  exact update _ _ _ _ _ _ _ _ _

theorem run (v : Axis V) (M : ℕ) (T : MM.Kernels) (pos : 0 < v.len)
    (p : V → V) (A B : Matrix V V K) (D : Finset V) (X : Store V K) (L : Matrix V V K) :
    valid (Isolated.run v M T pos p A B D X L) := by
  unfold Isolated.run
  apply valid.follow
  · apply paid_expr
    exact ServiceTime.bind_pos _ _
  intro x
  apply valid.follow
  · apply paid_expr
    exact pair_pos _
  intro y
  apply valid.follow
  · apply paid_expr
    exact tail_pos _
  intro l
  apply valid.follow
  · apply paid_expr
    exact vector_pos _
  intro s
  exact launch _ _ _ _ _ _ _ _ _ _ _ _

open LDMI.Check Global Global.Marked
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

theorem pivot (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ) (pos : 0 < v.len)
    (X : Store (Axes T I) K) (G : Square T I K) (B : Mat (Axes T I) K)
    (l : Finset T) (p : Pay T I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (q : Pay T I) :
    valid (Isolated.pivot kern v M R pos X G B l p A t d q) := by
  unfold Isolated.pivot
  apply valid.follow
  · apply paid_expr
    exact table_pos _ _
  intro μ
  apply valid.follow
  · apply paid_expr
    exact bits_pos _ _
  intro D
  apply valid.follow
  · apply paid_expr
    exact table_pos _ _
  intro r
  apply valid.follow (run _ _ _ _ _ _ _ _ _ _); intro z
  apply valid.follow
  · apply paid_expr
    exact pair_pos _
  intro Y
  apply valid.follow
  · apply paid_expr
    exact tail_pos _
  intro H
  exact paid_expr (ServiceTime.bind_pos _ _)

end Strict

end
end FastLDMI.Audit.PrivateBatch
/-! # The expanded response and service control edges all have positive time -/

open LDMI LDMI.Check Matrix
namespace FastLDMI.Audit.PrivateBatch
open Global Global.Marked Polar Numeric Numeric.Dynamic Arbor CellOrigin Subcalls
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 2500
namespace Strict

variable {O A B : Type}
def active (p : Book O A) := Live p.tape

theorem active.seq {p : Book O A} (h : active p)
    {g : A → Book O B} (u : ∀ z, active (g z)) : active (p >>= g) :=
  Live.append (Live.append h (live_units [.jump])) (u _)

theorem active.paid {q : Pulse A} (e : 0 < q.time) :
    active (O:=O) (paid q) := live_eval e

theorem active.ref {x : A} {g : A → Book O B} (u : active (g x)) :
    active (PrivateBatch.paid (Pulse.ref x) >>= g) :=
  Live.append (Live.append (live_eval (ref_pos x)) (live_units [.jump])) u

theorem active.cases (o : Option A) {f : Unit → Book O B} {g : A → Book O B}
    (h : active (f ())) (k : ∀ z, active (g z)) :
    active (branch o f g) := by
  cases o with
  | none => exact Live.append (live_units [.tag,.branch,.load]) h
  | some z => exact Live.append (live_units [.tag,.branch,.load]) (k z)

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Field K]
  {w : Worker T I K} (h : ∀ z, valid (w z))

include h
omit [DecidableEq T] [Field K] in
theorem performs (v : Axis (Axes T I)) (b : Axis I) (α : I → ℤ)
    (L : Mat (Axes T I) K) (t : Finset T) (d : Finset I)
    (o : Instruction T I K) (x : Band T I K) (on : ∀ y, 0 < (o y).time) :
    active (perform w v b α L t d o x) := by
  unfold perform
  apply active.seq
  · apply active.paid
    exact ServiceTime.bind_pos _ _
  intro p
  apply active.seq
  · apply active.paid
    exact pair_pos _
  intro y
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro s
  apply active.seq
  · apply active.paid
    exact pair_pos _
  intro X
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro G
  apply active.seq
  · apply active.paid
    exact ref_pos _
  intro C
  apply active.seq
  · apply active.paid
    exact ref_pos _
  intro A
  apply active.seq
  · apply active.paid
    exact ref_pos _
  intro u
  apply active.seq
  · apply active.paid
    exact on _
  intro z
  apply active.seq
  · apply active.paid
    exact ref_pos _
  intro D
  apply active.seq
  · apply active.paid
    exact ServiceTime.bind_pos _ _
  intro k
  apply active.seq
  · apply active.paid
    exact ServiceTime.bind_pos _ _
  intro m
  apply active.seq (p:=send w ⟨X,G,A,u,k,L,t,d,m⟩) (h _)
  intro a
  exact .paid (ServiceTime.bind_pos _ _)

variable [DecidableEq K] (c : Controller T I K) (α : I → ℤ)
theorem pivoted (x : Band T I K) (t : Finset T) (d : Finset I) :
    active (positive w c α x t d) := by
  unfold positive
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro p
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro A
  apply active.seq
  · apply active.paid
    exact ServiceTime.bind_pos _ _
  intro L
  apply active.seq
  · apply active.paid
    exact ref_pos _
  intro B
  apply active.ref
  exact performs h _ _ _ _ _ _ (Marked.change c.terminals c.pairs L t d) _
    (fun _ => ServiceTime.bind_pos _ _)

variable (next : ∀ U t d C, 0 < (c.side.next U t d C).time)
include next
theorem swapped (x : Packet T I K) (t : Finset T) (d : Finset I) :
    active (swap w c α x t d) := by
  unfold swap
  apply active.seq
  · apply active.paid
    exact ServiceTime.bind_pos _ _
  intro r
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro e
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro C
  apply active.seq (pivoted h _ _ _ _ _); intro y
  apply active.seq
  · apply active.paid
    exact ServiceTime.bind_pos _ _
  intro U
  apply active.seq
  · apply active.paid
    exact next _ _ _ _
  intro k
  exact .paid (ServiceTime.bind_pos _ _)

theorem received (x : Packet T I K) (p : Answer T I) :
    active (answer w c α x p) := by
  unfold answer
  apply active.cases _ (.paid (join_pos _ _))
  intro z
  apply active.seq
  · apply active.paid
    exact pair_pos _
  intro t
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro u
  apply active.seq
  · apply active.paid
    exact pair_pos _
  intro d
  apply active.seq
  · apply active.paid
    exact tail_pos _
  intro g
  apply active.seq (swapped h c α next _ _ _); intro y
  exact .paid (join_pos _ _)

end Strict

end
end FastLDMI.Audit.PrivateBatch
/-! # Positive entries on the selected alternate batch tape -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Numeric Numeric.Dynamic CellOrigin
noncomputable section

set_option maxHeartbeats 500000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {I K : Type} {m i n N u b : ℕ} [Field K] [DecidableEq K]
  {data : Label m i}

open Concrete Tier.Emit

open Subcalls

namespace Strict
variable {O A U V X J : Type}
theorem all_trials {s : Search O A U V X} {d : Data (Fin n) J}
    (ask : ∀ a, Positive (s.ask a)) (route : s.route.Funded)
    (answer : ∀ a z, active (s.respond a z)) {x y : A} {j : List O} {l : Tape}
    (r : trials s.run d x y j l) : Live l := by
  have attempt {z u i k} (e : s.run z u i k) : Live k := by
    obtain ⟨p,t,r,_,_,rfl⟩ := e
    exact ((((live_eval (ask _ _)).append (live_units _)).append (route.paid r)).append
      (live_units _)).append (answer z.1 p)
  obtain ⟨k,b,rfl⟩ := r
  suffices a : Live k from ((live_units _).append a).append (live_units _)
  generalize e : start = q at b
  clear e
  induction b with
  | done go => exact Trial.round_live (attempt go) _
  | more go _ _ _ ih =>
    exact ((Trial.round_live (attempt go) _).append
      ((live_number _).append (live_units _))).append ih

variable (g : Hardware) (v : g.Valid) (h : Geometry m i N u data)
    (s : Finder.Tied.Source K) (a : Fin i → ℤ) {p r : Bundle m i K}
    {j : List (Offers m i K)} {l : Tape}

theorem mounted_live (x : Spiral.Controls b N m i data.M)
    (z : mounted g v h s a x p r j l) : Live l := by
  let rig := Spiral.resize x.slots_ok (g.raw K h x)
  let find := Platter.Concrete.search (g.plan m i N x.useTies s)
    (ordinal _) (ordinal _) v.functional x.width
  let ctl := strip (Marked.control g.kernels (handler g h x.maxDepth)
    (rig.side (Platter.procedure find)))
  have prev := Upper.search_funded (c:=ctl) (r:=rig) (find:=find)
    (fun _ => ServiceTime.bind_pos _ _) a
  have point (z : Offers m i K) : valid (worker g h x.maxDepth z) :=
    pivot _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have advances (U t d C) : 0 < (ctl.side.next U t d C).time :=
    ServiceTime.bind_pos _ _
  exact all_trials (s:=queries (worker g h x.maxDepth) ctl rig find a)
    (d:=data) (x:=p) (y:=r) prev.request prev.route (received point ctl a advances) z

theorem batch_live (z : batch g v h s a p r j l) : Live l := by
  obtain ⟨k,t,rfl⟩ := z
  have e : 0 < (Spiral.stamp g.threshold N m i data.M).time := verified_pos _ _ _
  exact ((live_eval e).append (live_units [.store])).append (mounted_live g v h s a _ t)

open Reduction.Physical (labels Costs)
open Blocking.Tree.BandInput.Swift (Reader)
theorem program_live {ω : Reader} {q : TS2.Plant.Code} {ok : q.Valid}
    (a : Settings ω q ok) {n x y : ℕ} {w : Costs n x y} {p r : Main n x y K}
    {j : List (Call n x y K)} {l : Tape} (z : execute a K n x y w p r j l) : Live l :=
  batch_live _ a.property _ _ _ z

end Strict

end
end FastLDMI.Audit.PrivateBatch
/-! # No zero-clock tokens after the replacement -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Numeric Numeric.Dynamic Subcalls
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500

section Generic
variable {A B C O K : Type} [Field K] [DecidableEq K] {m i : ℕ}
    {p : Bank m i K} {op : Scaling.Task A B}

namespace Strict

variable {b : Subcalls.Book p} {alt : Alternate O m i K}
    {s : Translation op} {u : Program O A B}
    (h : ∀ ⦃w x y j k⦄, alt w x y j k → Live k)

include h
theorem every (v : b.Funded) (e : b.Listed s) (g : Replace b alt s u)
    {x y j k} (d : u x y j k) : Live k := by
  cases g with
  | keep => exact v.listed e d.2
  | batch => exact h d

theorem through (v : b.Funded) (s : Boundary.Ready p)
    {t : Boundary.Stream m i K} {l q : List Token} {j : List O}
    (g : Mirror b alt t l j q) : Charged q := by
  induction g with
  | endList => intro _ e;cases e
  | outer _ _ ih => exact (charged_one (u:=.outer _) Nat.zero_lt_one).append ih
  | localRun y _ ih =>
    have e : 0 < (inlineLine p y).ticks := by
      cases y with
      | unit => exact Nat.zero_lt_one
      | method m => exact s.positive m
    exact (charged_one e).append ih
  | serve d _ ih =>
    obtain ⟨q,u,e,a,_,t⟩ := d
    exact (every h v e a t).charged.append ih

end Strict
end Generic

section Public
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : ExecutionLog a test n x y}
    {l q : List Token} {j : List (Call n x y K)}

theorem whole_live (e : Whole a test r l j q) : Charged q := by
  letI := test.equality
  obtain ⟨_,_,u⟩ := e
  exact Strict.through (alt:=execute a K n x y) (fun ⦃_ _ _ _ _⦄ x => Strict.program_live a x)
    (Subcalls.Book.compiled_funded a K n x y) (Boundary.compiled_productive a K n x y) u

theorem accounted (e : Evaluates a test J s r) :
    letI := test.equality
    ∃ l j q, Instructions a test r l ∧ Whole a test r l j q ∧ Charged q ∧
      q.length ≤ clock q ∧
      clock q + saved (difference a K n x y) j = r.cost ∧ clock q + 29*j.length ≤ r.cost ∧
      (j.map fun z => (issued a K n x y z).time).sum ≤ clock q ∧
      q.filterMap Token.external = l.filterMap Token.external := by
  letI := test.equality
  obtain ⟨l,j,q,h,t,p⟩ := evaluated e
  have b := whole_live t
  exact ⟨l,j,q,h,t,b,b.length_le,p⟩

end Public

end
end FastLDMI.Audit.PrivateBatch
