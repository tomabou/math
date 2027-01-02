import NR15.Flag.Execution
import NR15.Flag.Trial

/-! From individual numerical events to the tail estimate. In particular
a short motion can be followed by a consumption in the same pass,
without an intermediate observation. The accounting works also if a
partial exposure precedes that motion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Tail
open NR53 Snapshot Finset
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {U V W : Snapshot r p e} {B : Counts} {X Y Z K : Selection p}
  {T : Selection r} {f Q a l k g h q b m t δ d : ℕ}

def observed (V : Snapshot r p e) (H : Selection p) :=
  {V with marks := align V.chosen V.marks H}

def observeCounts (V : Snapshot r p e) (H : Selection p) : Counts :=
  ⟨0,0,((observed V H).marks \ V.marks).card,(V.marks \ (observed V H).marks).card,0⟩

def exchange (V : Snapshot r p e) (K : Selection p) (T : Selection r) :=
  {V with chosen := K, live := T}

def consume (V : Snapshot r p e) (K : Selection p) (T : Selection r) (Y Z : Selection p) :=
  observed (exchange V K T) (changed Y Z)

def shiftCount (V : Snapshot r p e) (δ d : ℕ) : Counts :=
  ⟨d,V.live.card*δ,0,0,0⟩

structure Shift (A : Mat F r p) (c : Fin p → ℤ) (V W : Snapshot r p e) (δ d : ℕ) : Prop where
  ok : W.valid A c
  chosen : V.chosen = W.chosen
  marks : V.marks = W.marks
  live : W.live = V.live
  small : W.vertices ≤ V.vertices
  inc : ∀ i ∈ V.live, W.dual.price i - V.dual.price i ≤ δ
  gain : cost W.dual.price V.live - cost V.dual.price V.live +
    W.dual.total - V.dual.total = d
  progress : V.live.card*δ ≤ 16*d

theorem Shift.action (u : Shift A c V W δ d) :
    Action A c V W (shiftCount V δ d) :=
  .move _ _ u.ok u.chosen u.marks u.live u.small u.inc u.gain u.progress

theorem Shift.id (v : V.valid A c) : Shift A c V V 0 0 := by
  refine ⟨v,rfl,rfl,rfl,le_rfl,?_,?_,?_⟩ <;> simp

theorem Execution.valid (u : Execution A c f Q h q b U X V Y B t a l k g) :
    V.valid A c := u.ledger.history.prefix.account.valid

variable {D : Counts} {H : Selection p} {a' k' : ℕ}

theorem prepare (ok : V.valid A c)
    (agree : Z ∩ H = V.chosen ∩ H) (good : Guard f Y Z V.marks H) :
    History A c f Q V Y (observed V H) Z (observeCounts V H) 1 0 (distance Y Z) := by
  simpa only [Counts.zero,Counts.append,Nat.zero_add,observed,observeCounts] using
    History.watch (q:=Q) (History.start ok) (Z:=Y) Z H agree good

theorem History.advance (v : History A c f Q U X V Y B a 0 k)
    (u : Shift A c V W δ d) :
    History A c f Q U X W Y (B.append (shiftCount V δ d)) a 0 k :=
  .silent v u.action u.marks

theorem History.consume (v : History A c f Q U X V Y B a 0 k)
    (hf : 0 < f) (tight : Tight A (markedCost c V.marks) V.dual V.chosen V.live K T)
    (agree : Z ∩ changed Y Z = K ∩ changed Y Z) :
    History A c f Q U X (Tail.consume V K T Y Z) Z
      ((B.append Counts.zero).append (observeCounts (exchange V K T) (changed Y Z)))
      (a+1) 0 (k+distance Y Z) :=
  .watch (.silent v (.tie tight) rfl) Z _ agree (Guard.full hf _ _ _)


def charge (h q b t δ : ℕ) :=
  if b < t then side h t else depth δ + q

theorem contracted {j : ℕ} (v : j < m) :
    Progress h q b t m j δ (charge h q b t δ) := by
  rw [charge]
  split
  · exact .contracted v
  next small => exact .final v (le_of_not_gt small)

/-- A prepared motion that stops at the cap or contracts one edge.
Nothing is observed at the far endpoint of the motion. -/
theorem Execution.travel
    (pre : Execution A c f Q h q b U X V Y B t a l k g)
    (active : 0 < V.live.card) (tree : pending V ≤ 3 * V.live.card)
    (agree : Z ∩ H = V.chosen ∩ H) (good : Guard f Y Z V.marks H)
    (move : Shift A c (observed V H) W δ d)
    (ends : W.vertices < V.vertices ∨ b < V.live.card ∧ cap h V.live.card ≤ δ) :
    Execution A c f Q h q b U X W Z
      (B.append ((observeCounts V H).append (shiftCount V δ d)))
      (t+1) (a+1) l (k+distance Y Z) (g+charge h q b V.live.card δ) := by
  have u := (prepare (Q:=Q) pre.valid agree good).advance move
  refine Execution.pass (δ:=δ) pre u (by decide) active tree (by simp [observeCounts,
    shiftCount,Counts.append,observed]) ?_
  have same : W.live = V.live := move.live
  rcases ends with p|⟨z,u⟩
  · apply contracted
    exact by rw [pending,pending,same]; omega
  rw [charge,ite_eq_left z]
  exact .capped (by rw [pending,pending,same]; exact Nat.add_le_add_right move.small _) u

/-- At most one look-ahead and one successful exchange are charged
between successive passes. Zero width is permitted on success. -/
theorem Execution.take
    (pre : Execution A c f Q h q b U X V Y B t a l k g)
    (hf : 0 < f) (tree : pending V ≤ 3 * V.live.card)
    (agree : Z ∩ H = V.chosen ∩ H) (good : Guard f Y Z V.marks H)
    (move : Shift A c (observed V H) W δ d)
    (tight : Tight A (markedCost c W.marks) W.dual W.chosen W.live K T)
    (less : T.card < W.live.card)
    (P : Selection p) (new : P ∩ changed Z P = K ∩ changed Z P) :
    Execution A c f Q h q b U X (consume W K T Z P) P
      (B.append (((observeCounts V H).append (shiftCount V δ d)).append
        (observeCounts (exchange W K T) (changed Z P))))
      (t+2) (a+2) l (k+(distance Y Z+distance Z P)) (g+charge h q b V.live.card δ) := by
  have u := ((prepare (Q:=Q) pre.valid agree good).advance move).consume hf tight new
  have eq : W.live = V.live := move.live
  have s : W.vertices ≤ V.vertices := move.small
  rw [eq] at less
  refine Execution.pass (δ:=δ) pre u le_rfl (lt_of_le_of_lt (Nat.zero_le _) less)
    tree (by simp [Counts.append,shiftCount,observeCounts,observed]) (contracted ?_)
  change W.vertices + T.card < V.vertices + V.live.card
  omega


/-- Unbuffered final band. The stored bit ledger is no longer read.
Full exposure and realization are paid by the final surcharge. -/
theorem Execution.last
    (pre : Execution A c f Q h q b U X V Y B t a l k g)
    (tree : pending V ≤ 3*V.live.card) (small : V.live.card ≤ b)
    (move : Shift A c V W δ d)
    (tight : Tight A (markedCost c W.marks) W.dual W.chosen W.live K T)
    (ends : W.vertices < V.vertices ∨ T.card < W.live.card) :
    Execution A c f Q h q b U X (exchange W K T) Y
      (B.append (shiftCount V δ d)) t a l k (g+(depth δ + q)) := by
  have u : History A c f Q V Y (exchange W K T) Y (shiftCount V δ d) 0 0 0 := by
    have s : History A c f Q V Y V Y Counts.zero 0 0 0 := .start pre.valid
    have w := History.silent (s.advance move) (.tie tight) rfl
    simpa only [Counts.append,Counts.zero,Nat.zero_add,Nat.add_zero,exchange,shiftCount] using w
  have le := card_le_card tight.sub
  have sm := move.small
  rw [move.live] at le ends
  have act : 0 < V.live.card := by
    unfold pending at tree
    omega
  refine Execution.pass (δ:=δ) pre u (by decide) act tree le_rfl (.final ?_ small)
  change W.vertices + T.card < V.vertices + V.live.card
  omega

/-- One individual movement includes its mandatory maximum consumption,
without changing any marks. At most one new release is needed to restore
the stored memberships to the post-movement values. -/
theorem Execution.individual
    (pre : Execution A c f Q h q b U X V Y B t a l k g)
    (ok : W.valid A c) (same : V.amount c = W.amount c) (marks : V.marks = W.marks)
    (sub : W.live ⊆ V.live) (shrink : 8*W.vertices ≤ 7*V.vertices)
    (pos : 0 < V.vertices) (old : Y.card ≤ Q) (new : W.chosen.card ≤ Q) :
    Execution A c f Q h q b U X W W.chosen
      (B.append ⟨0,0,0,0,1⟩) t a (l+1) (k+distance Y W.chosen) g := by
  have u : History A c f Q V Y W Y ⟨0,0,0,0,1⟩ 0 0 0 :=
    .silent (.start pre.valid) (.shrink ok same marks sub shrink pos) marks
  have m : pending W ≤ pending V :=
    Nat.add_le_add (by omega : W.vertices ≤ V.vertices) (card_le_card sub)
  have v := Execution.quiet pre u m (Nat.zero_le _)
  have s := Execution.release v W.chosen (by simp) old new
  simpa only [Nat.add_zero,mul_one,Nat.add_sub_cancel] using s

def limit (h b t : ℕ) := if b < t then cap h t else 0

theorem fixed_limit [DecidableEq F] :
    Fixed F (fun z : (ℕ × ℕ) × ℕ => limit z.1.1 z.1.2 z.2) := by
  have w := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  have u := (w.fst.fst.quot w.snd).inc (.num 1)
  exact (w.fst.snd.lt w.snd).by_test (u.times u) (.num 0)

theorem limit_sq (h b t : ℕ) (v : b < t) :
    limit h b t = side h t ^ 2 := by simp [limit,v,cap,pow_two]

end NR15.Flag.Tail

