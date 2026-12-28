import GMP.Queries.Channels.Source
import GMP.Queries.Bounds.Sizes

/-!
# Tag numbers and scalar coordinates of the calendar comparison

A count is an enumeration length. The data compared at one tag use
separate scalar fields. Both the count and the number of fields can
be vastly larger than the occurrence-name bound. The identities here
keep the depth symbolic, including in the installed layers.
-/

namespace GMP.Queries.TagChecks

open Keys

variable {X Y V W : Type} {D : Choice X Y} {h t r w : ℕ}

/-- Total tag count, excess of zero over nonzero tags, total number
of scalar key fields, and the two fixed-record count costs. -/
structure Census (D : Choice X Y) (h t r w : ℕ) : Prop where
  all : (D.nz.count h).1 + (D.zero.count h).1 = t
  more : (D.nz.count h).1 + r = (D.zero.count h).1
  fields : D.nz.kind.width + D.zero.kind.width = w
  left : (D.nz.count h).2 + 3 = 3 * D.nz.kind.width
  right : (D.zero.count h).2 + 3 = 3 * D.zero.kind.width

theorem Census.flip (p : Census D h t r w) : Census D.flip h t r w :=
  ⟨p.all,p.more,p.fields,p.left,p.right⟩

theorem Census.pre (p : Census D h t r w) (f : V → X) (g : W → Y) :
    Census (D.pre f g) h t r w :=
  ⟨p.all,p.more,p.fields,p.left,p.right⟩

theorem Census.duplicate (p : Census D h t r w) :
    Census D.duplicate h (t^2) (r^2) (4*w) := by
  have e := p.all
  have f := p.more
  have g := p.fields
  have l := p.left
  have m := p.right
  constructor <;>
    simp only [Choice.duplicate,Choice.sum,Choice.pre,Test.reindex,Test.or,Test.and,
      plus,multiply,Cost.bind,Cost.mul,Cost.add,Format.width]
  · rw [← e]
    ring
  · rw [← f]
    ring
  all_goals omega

theorem Census.repeated (p : Census D h t r w) (k : ℕ) :
    Census (D.repeat k) h (t^(2^k)) (r^(2^k)) (4^k*w) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,pow_one,pow_one,one_mul]
    exact p
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_mul,pow_succ' (4:ℕ),mul_assoc]
    exact ih.duplicate

theorem Census.walk (p : Census D h t r w) (k : ℕ) :
    Census (Choice.walk k D) h (t^(2^k)) (r^(2^k)) (4^k*w) := by
  induction k generalizing X t r w with
  | zero =>
    rw [pow_zero,pow_zero,pow_one,pow_one,one_mul]
    exact p
  | succ k ih =>
    rw [pow_succ' (2:ℕ),pow_mul,pow_mul,pow_succ (4:ℕ),mul_assoc]
    exact ih p.duplicate

theorem smaller (h : ℕ) : Census Keys.smaller h (2*h+1) 1 3 := by
  constructor <;> simp only [Keys.smaller,Test.or,Test.flip,less,equal,plus,Cost.bind,
    Cost.add,Cost.ret,Format.width]
  all_goals omega

theorem grid (d b h : ℕ) :
    Census (Keys.grid d b) h ((2*h+1)^(2^(d+b))) 1 (3*4^(d+b)) := by
  have p := ((((smaller h).repeated d).flip).repeated b).flip
  rw [one_pow,one_pow,← pow_mul,← pow_add] at p
  rw [pow_add (4:ℕ),show 3 * (4^d * 4^b) = 4^b * (4^d * 3) by ring]
  exact p

theorem Census.gate (p : Census D h t r w) :
    Census (Anchor.gate D) h (t+2*h) (r+2*h) (w+3) := by
  have e := p.all
  have f := p.more
  have g := p.fields
  have l := p.left
  have m := p.right
  constructor <;>
    simp only [Anchor.gate,Anchor.matchId,Choice.pre,Test.reindex,Test.or,Test.and,Test.flip,
      equal,less,plus,multiply,Cost.bind,Cost.mul,Cost.add,Cost.ret,Format.width,one_mul] <;>
    omega

theorem full (R : Type) (a d b h : ℕ) :
    Census (Choice.walk a (Anchor.test (A := R) (d+1) b)) h
      (((2*h+1)^(2^(d+1+b))+2*h)^(2^a)) ((2*h+1)^(2^a))
      (4^a*(3*4^(d+1+b)+3)) := by
  have e := (grid (d+1) b h).gate
  rw [Nat.add_comm 1] at e
  exact (e.pre (fun x : (ℕ × R) × Anchor.Tuple (d+1) => (x.1.1,x.2)) id).walk a

/-- The two identities concern the actual integer produced by the
count code and the cost of computing that integer. -/
theorem exact_count (R : Type) (a d b h : ℕ) :
    let T := Channels.walk R a d b
    2*(T.count h).1 + (2*h+1)^(2^a) = ((2*h+1)^(2^(d+1+b))+2*h)^(2^a) ∧
      (T.count h).2 + 3 = 3*T.kind.width := by
  have p := full R a d b h
  refine ⟨?_,p.left⟩
  have e := p.all
  rw [← p.more] at e
  dsimp only [Channels.walk]
  exact (by omega)

/-- Both kinds have equal width after the first duplication. -/
theorem width_walk (k : ℕ) (D : Choice X Y) :
    (Choice.walk (k+1) D).nz.kind.width = (Choice.walk (k+1) D).zero.kind.width := by
  induction k generalizing X with
  | zero =>
    change D.duplicate.nz.kind.width = D.duplicate.zero.kind.width
    simp only [Choice.duplicate,Choice.pre,Choice.sum,Test.reindex,Test.or,Test.and,Format.width]
    omega
  | succ k ih => exact ih D.duplicate

theorem exact_fields (R : Type) (a d b : ℕ) (ha : 0 < a) :
    2*(Channels.walk R a d b).kind.width = 4^a*(3*4^(d+1+b)+3) := by
  cases a with
  | zero => omega
  | succ k =>
    have e := (full R (k+1) d b 0).fields
    rw [← width_walk,← two_mul] at e
    exact e

/-- The largest installed port depths are 2 and 4. A uniform polynomial
in the comparison width, with an absolute degree when the walk depth
is fixed, bounds the count itself. -/
theorem bound (R : Type) (a h d b : ℕ) (hd : d ≤ 2) (hb : b ≤ 4) :
    ((Channels.walk R a d b).count h).1 < (2*h+1)^(129*2^a) := by
  have e := (exact_count R a d b h).1
  have one : 0 < (2*h+1)^(2^a) := Nat.pow_pos (by omega)
  refine lt_of_lt_of_le (b := ((2*h+1)^(2^(d+1+b))+2*h)^(2^a)) ?_ ?_
  · omega
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have k : 2^(d+1+b) ≤ 128 :=
    show 2^(d+1+b) ≤ 2^7 from Nat.pow_le_pow_right (by decide) (by omega)
  have u := Nat.pow_le_pow_right (n := 2*h+1) (by omega) k
  have v := Nat.mul_le_mul_left (2*h)
    (show 1 ≤ (2*h+1)^128 from Nat.pow_pos (by omega))
  rw [pow_succ' (2*h+1) 128,add_mul,one_mul]
  omega

theorem bits (R : Type) (a h d b : ℕ) (hd : d ≤ 2) (hb : b ≤ 4) :
    ((Channels.walk R a d b).count h).1 <
      2^(Nat.clog 2 (2*h+1)*(129*2^a)) := by
  rw [pow_mul]
  exact (bound R a h d b hd hb).trans_le
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

theorem installed (R : Type) (w d b : ℕ) (hd : d ≤ 2) (hb : b ≤ 4) :
    let a := Levels.digits Bounds.exponent
    let h := Schedule.width Bounds.exponent w
    ((Channels.walk R a d b).count h).1 <
      2^(Nat.clog 2 (2*h+1)*(129*2^a)) :=
  bits R _ _ d b hd hb

open GMP.Cost GMP.Structures

/-- The tag directory and row slots are initialized individually. -/
theorem start (R : Type) (a d b h M : ℕ) :
    let T := Channels.walk R a d b
    let N := (T.count h).1
    (Index.build T (M,h)).2 = 32 + 3*T.kind.width + 11*(M*N) + 17*N := by
  have c := (exact_count R a d b h).2
  simp only [Index.build,Cost.bind,Cost.mul,Cost.add,frame,Buckets.start,Trie.alloc_cost,
    Rings.start_cost]
  omega

theorem loop_floor {A : Type} (n : ℕ) (step : ℕ → A → Run A) (x : A) :
    2*n+1 ≤ (loop n step x).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [loop_succ]
    dsimp only
    omega

/-- Every installed tag costs at least its own loop control, irrespective
of the row data, the success flag, or the validity of the index state. -/
theorem visit (T : Test X Y) (s : Index.State) (x : Index.Row X) (y : Y) (on : Bool) :
    2*s.1+1 ≤ (Index.query T (s,y)).2 ∧ 2*s.1+1 ≤ (Index.change T (s,on,x)).2 := by
  constructor
  · unfold Index.query Index.sweep
    apply loop_floor
  · unfold Index.change Cost.frame Mutations.fan
    apply loop_floor

end GMP.Queries.TagChecks
