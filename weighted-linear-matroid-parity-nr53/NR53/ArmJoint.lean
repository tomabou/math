import NR53.SlotRank
import NR53.UnionCost
import NR53.GuardTrace

/-! The ascent reads two block names, two parent names, two seats
and one more block name. The accumulator stores the reversed arms. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
section
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

section

abbrev ArmIndex := ℕ × Union.Links × Mem ℕ × Mem Seat
abbrev Ends := ℕ × ℕ × Ids × Ids
abbrev Climber := ArmIndex × Ends

def nameOf (a : ArmIndex) (i : ℕ) := Union.find a.2.1 a.1 i
def predOf (a : ArmIndex) (i : ℕ) := Union.read a.2.2.1 i

def different (w : Climber) := !(decide (nameOf w.1 w.2.1 = nameOf w.1 w.2.2.1))

def preferRight (a : ArmIndex) (i j : ℕ) :=
  let u := predOf a i
  let v := predOf a j
  earlier (a.2.2.2 u) (a.2.2.2 v) || decide (nameOf a u = i)

def climbStep (w : Climber) : Climber :=
  let a := w.1
  let r := w.2
  let i := nameOf a r.1
  let j := nameOf a r.2.1
  (a,if preferRight a i j then
    (r.1,predOf a j,r.2.2.1,Tape.push r.2.2.2 j)
  else
    (predOf a i,r.2.1,Tape.push r.2.2.1 i,r.2.2.2))

structure Named (e : V → ℕ) (c : Config V) (s : UMP.HI.State V F) (a : ArmIndex) : Prop where
  inj : Function.Injective e
  cap : logFactor (Fintype.card V) ≤ a.1
  blocks : Union.Represents e s.block a.2.1
  pred : ∀ z, s.block z = z → predOf a (e z) = e (s.parent z)
  slots : ∀ x, s.Listed x → a.2.2.2 (e x) = seat c s x

variable {e : V → ℕ} {a : ArmIndex}

omit [Field F] [DecidableEq F] in
theorem Named.get (h : Named e c s a) (x : V) : nameOf a (e x) = e (s.block x) :=
  h.blocks.get h.cap x

theorem Named.follows (h : Named e c s a) (ok : c.ChartSource s) (x : V) :
    predOf a (e (s.block x)) = e (jump s x) := h.pred _ (ok.1.2.2.fixed _)

theorem Named.direction (h : Named e c s a) (ok : c.ChartSource s) (act : s.Available)
    (order : SlotOrder s) (bound : Bounded s) (m : s.Listed x) (n : s.Listed y) :
    preferRight a (e (s.block x)) (e (s.block y)) = c.moveRight s x y := by
  have l := listed_jump ok act m
  have r := listed_jump ok act n
  unfold preferRight
  simp only [h.follows ok,h.get,h.slots _ l,h.slots _ r,earlier_iff ok order bound l r,
    h.inj.eq_iff,moveRight]
  rfl

end

/-! Equality of the two current block names characterizes completion.
This condition does not compare paths. -/
section
variable {e : V → ℕ} {a : ArmIndex}

section

def disjoint (s : UMP.HI.State V F) (p q : List V) :=
  ∀ i ∈ p, ∀ j ∈ q, s.block i ≠ s.block j

omit [Field F] [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem at_joint (w : Walks s) (l : ToJoint s u x p) (r : ToJoint s v y q)
    (same : s.block u = s.block v) (sep : disjoint s p q) (eq : s.block x = s.block y) :
    p = [] ∧ x = u ∧ q = [] ∧ y = v := by
  rcases l.endpt w with ⟨rfl,rfl⟩|i <;> rcases r.endpt w with ⟨rfl,rfl⟩|j
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact (r.away _ j (same.symm.trans eq)).elim
  · exact (l.away _ i (same.trans eq.symm)).elim
  · exact (sep _ i _ j eq).elim

def point (e : V → ℕ) (a : ArmIndex) (x y : V) (b d : List V) : Climber :=
  (a,e x,e y,Tape.raw e b,Tape.raw e d)

omit [Field F] [DecidableEq F] in
theorem check_point (h : Named e c s a) (x y : V) (b d : List V) :
    different (point e a x y b d) = !decide (s.block x = s.block y) := by
  simp only [different,point,h.get,h.inj.eq_iff]

theorem shift_point (h : Named e c s a) (ok : c.ChartSource s) (act : s.Available)
    (order : SlotOrder s) (bound : Bounded s) (m : s.Listed x) (n : s.Listed y)
    (b d : List V) :
    climbStep (point e a x y b d) =
      if c.moveRight s x y then point e a x (jump s y) b (d ++ [s.block y])
      else point e a (jump s x) y (b ++ [s.block x]) d := by
  simp only [climbStep,point,h.get,h.direction ok act order bound m n,
    h.follows ok,Tape.push_raw]
  split <;> rfl

end

/-! The executable walk reconstructs the two ordered entrance lists.
The exact number of successful tests is the total number of arrivals. -/
theorem climb_arms (h : Named e c s a) (bank : c.Bank) (ok : c.ChartSource s)
    (act : s.Available) (order : SlotOrder s) (bound : Bounded s)
    (lu : s.labeled u = true) (lv : s.labeled v = true) (same : s.block u = s.block v)
    {x y : V} {p q : List V} (l : ToJoint s u x p) (r : ToJoint s v y q)
    (m : s.Listed x) (n : s.Listed y) (sep : disjoint s p q) (b d : List V) :
    Guard.Trace different climbStep (point e a x y b d)
      ((entrances s p).length + (entrances s q).length)
      (point e a u v (b ++ (entrances s p).reverse) (d ++ (entrances s q).reverse)) := by
  by_cases eq : s.block x = s.block y
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := at_joint ok.2.2.1.walks l r same sep eq
    simp only [entrances,List.filter_nil,List.reverse_nil,List.append_nil,List.length_nil]
    exact .halt (by simp [check_point h,eq])
  have non : different (point e a x y b d) = true := by simp [check_point h,eq]
  have rule := pushRight bank ok l r lu lv same eq
  cases t : c.moveRight s x y with
  | true =>
    obtain ⟨q',r',sub,ep⟩ := arm_pop bank ok r (rule.1 t)
    rw [ep,List.length_append,List.length_singleton,← Nat.add_assoc,
      List.reverse_append,List.reverse_singleton,← List.append_assoc]
    refine .more non ?_
    rw [shift_point h ok act order bound m n,t,ite_eq_left rfl]
    exact climb_arms h bank ok act order bound lu lv same l r' m (listed_jump ok act n)
      (fun i hi j hj => sep i hi j (sub hj)) _ _
  | false =>
    obtain ⟨p',l',sub,ep⟩ := arm_pop bank ok l (rule.2 t)
    rw [ep,List.length_append,List.length_singleton,Nat.add_right_comm _ 1,
      List.reverse_append,List.reverse_singleton,← List.append_assoc]
    refine .more non ?_
    rw [shift_point h ok act order bound m n,t,ite_eq_right Bool.false_ne_true]
    exact climb_arms h bank ok act order bound lu lv same l' r (listed_jump ok act m) n
      (fun i hi => sep i (sub hi)) _ _
termination_by (entrances s p).length + (entrances s q).length
decreasing_by all_goals simp only [ep,List.length_append,List.length_singleton]; omega

end

end

/-! Constant many disjoint-set lookups per iteration. -/
section
variable {F : Type} [Field F] [DecidableEq F]

noncomputable def climbFee (w : Climber) : ℝ := w.1.1+1

theorem fee_pos : Budget climbFee := by intro i; simp [climbFee]

theorem paid_name {i : Climber → ℕ} (k : Paid F id i climbFee) :
    Paid F id (fun w : Climber => nameOf w.1 (i w)) climbFee := by
  have z : Paid F id id climbFee := Paid.input
  exact Union.paid_find z.fst.snd.fst z.fst.fst k fee_pos (fun w => by simp [climbFee])

theorem paid_different : Paid F id different climbFee := by
  have z : Paid F id id climbFee := Paid.input
  exact ((paid_name z.snd.fst).pair (paid_name z.snd.snd.fst)).thenFixed
    (Fixed.left.eq Fixed.right).neg fee_pos

theorem paid_prefer {i j : Climber → ℕ} (k : Paid F id i climbFee) (l : Paid F id j climbFee) :
    Paid F id (fun w : Climber => preferRight w.1 (i w) (j w)) climbFee := by
  have z : Paid F id id climbFee := Paid.input
  have u := (z.fst.snd.snd.fst.pair k).thenFixed (Union.fixed_read Fixed.left Fixed.right) fee_pos
  have v := (z.fst.snd.snd.fst.pair l).thenFixed (Union.fixed_read Fixed.left Fixed.right) fee_pos
  have i' := (z.fst.snd.snd.snd.pair u).thenFixed (Fixed.left.get Fixed.right) fee_pos
  have j' := (z.fst.snd.snd.snd.pair v).thenFixed (Fixed.left.get Fixed.right) fee_pos
  exact ((i'.pair j').pair ((paid_name u).pair k)).thenFixed
    ((fixed_earlier Fixed.left.fst Fixed.left.snd).either (Fixed.right.fst.eq Fixed.right.snd)) fee_pos

theorem paid_climbStep : Paid F id climbStep climbFee := by
  have z : Paid F id id climbFee := Paid.input
  have i := paid_name z.snd.fst
  have j := paid_name z.snd.snd.fst
  have w := Fixed.var (X := (Climber × ℕ × ℕ) × Bool) (F := F)
  have m := w.fst.fst.fst.snd.snd.fst
  have r := w.fst.fst.snd
  have left := ((Union.fixed_read m w.fst.snd.fst).pair (r.snd.fst.pair
    ((Tape.fixed_push r.snd.snd.fst w.fst.snd.fst).pair r.snd.snd.snd)))
  have right := r.fst.pair ((Union.fixed_read m w.fst.snd.snd).pair
    (r.snd.snd.fst.pair (Tape.fixed_push r.snd.snd.snd w.fst.snd.snd)))
  exact ((z.pair (i.pair j)).pair (paid_prefer i j)).thenFixed
    (w.fst.fst.fst.pair (w.snd.branch right left)) fee_pos

theorem paid_climb {I : Type*} (x y : I → Climber) (n k : I → ℕ)
    (t : ∀ i, Guard.Trace different climbStep (x i) (n i) (y i))
    (l : ∀ i, n i ≤ k i) :
    Paid F (fun i => (x i,k i)) y (fun i => ((n i:ℝ)+1)*climbFee (x i)) :=
  Guard.trace_paid (b := climbStep) fee_pos (fun _ => rfl) paid_different paid_climbStep x y n k t l

end

/-! Combining the trace with the fork specification. The universal
bound on the fuel comes from the absence of repetitions. -/
section
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

section
variable {e : V → ℕ} {a : ArmIndex}

def countIn (s : UMP.HI.State V F) (f : UMP.HI.Fork V) := (entrances s f.arms).length

def report (e : V → ℕ) (a : ArmIndex) (s : UMP.HI.State V F) (f : UMP.HI.Fork V) :=
  point e a f.left f.right (entrances s f.high).reverse (entrances s f.low).reverse

omit [Field F] [Fintype V] [DecidableEq V] [DecidableEq F] in
theorem arm_names (s : UMP.HI.State V F) (f : UMP.HI.Fork V) :
    entrances s f.arms = entrances s f.high ++ entrances s f.low := List.filter_append _ _

omit [Field F] [DecidableEq F] in
theorem countIn_le (forest : Forest s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) : countIn s f ≤ Fintype.card V :=
  (List.Nodup.filter _ (fork_ends forest lx ly found).2.2).length_le_card

theorem arm_trace (h : Named e c s a) (bank : c.Bank) (ok : c.ChartSource s)
    (act : s.Available) (order : SlotOrder s) (bound : Bounded s)
    (m : s.Listed x) (n : s.Listed y) (found : s.fork x y = some f) :
    Guard.Trace different climbStep (a,e x,e y,Tape.nil,Tape.nil) (countIn s f)
      (report e a s f) := by
  have forest := ok.2.2.1
  have lx := (listed_label ok m).1
  have ly := (listed_label ok n).1
  obtain ⟨l,r,_⟩ := fork_ends forest lx ly found
  have sep : disjoint s f.high f.low := by
    intro i hi j hj
    obtain ⟨u,w⟩ := r.cut
    exact (forest.fork_sides lx ly found).1 i hi j (by rw [w];simp [hj])
  have t := climb_arms h bank ok act order bound (forest.tracked.exits.last found)
    (forest.tracked.exits.right found) (s.fork_spec found).1 l r m n sep [] []
  simpa only [countIn,arm_names,List.length_append,report,point,Tape.raw_nil,
    List.nil_append] using t

end

/-! A pending entrance on the short side accounts for itself. Every
other entrance accounts for its listed parent on the short side.
Within one arm these latter parents are all distinct. -/
theorem entrance_path (ok : c.ChartSource s) (a : ToJoint s u x p)
    (m : z ∈ entrances s p) : Pending s z ∧ z ∈ s.path x := by
  obtain ⟨hz,un⟩ := in_entrances.mp m
  have k := entered ok.2.2.2 (arm_chain ok.2.2.1 a) hz (a.away z hz)
  rw [ok.2.2.1.tracked.names.waiting _ un] at k
  obtain ⟨w,hw⟩ := a.cut
  exact ⟨⟨k,un⟩,by rw [hw]; simp [hz]⟩

def token (c : Config V) (s : UMP.HI.State V F) (z : V) : Bool × V :=
  (c.base z,if c.base z then z else s.parent z)

theorem token_mem (ok : c.ChartSource s) (act : s.Available) (pool : PendingPool s)
    (cover : s.vl.Cover s.pool) (pend : Pending s z) :
    token c s z ∈ (univ : Finset Bool) ×ˢ part c.base 0 s.pool := by
  have flip := ok.1.1.bi.flip (ok.1.1.entry.edge z pend)
  obtain ⟨i,m⟩ := listed_parent ok act pend
  cases h : c.base z with
  | true => simp [token,h,part,pool _ pend.1 pend.2]
  | false =>
    have t : c.base (s.parent z) = true :=
      Bool.eq_true_of_not_eq_false fun e => flip (h.trans e.symm)
    simp [token,h,part,t,cover i _ m]

theorem arm_space (ok : c.ChartSource s) (act : s.Available) (pool : PendingPool s)
    (cover : s.vl.Cover s.pool) (a : ToJoint s u x p) :
    (entrances s p).length ≤ 2 * (part c.base 0 s.pool).card := by
  obtain ⟨w,hw⟩ := a.cut
  have nd := ok.2.2.1.simple _ a.label
  rw [hw] at nd
  have h : (entrances s p).Nodup :=
    List.Nodup.filter _ (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2
  rw [← List.toFinset_card_of_nodup h,← Fintype.card_bool,
    ← Finset.card_univ,← Finset.card_product]
  apply card_le_card_of_injOn (token c s)
  · exact fun i hi => token_mem ok act pool cover (entrance_path ok a (List.mem_toFinset.mp hi)).1
  · intro i hi j hj e
    have b := congrArg Prod.fst e
    have d := congrArg Prod.snd e
    change c.base i = c.base j at b
    obtain ⟨pi,mi⟩ := entrance_path ok a (List.mem_toFinset.mp hi)
    obtain ⟨pj,mj⟩ := entrance_path ok a (List.mem_toFinset.mp hj)
    cases eq : c.base j with
    | true => simpa [token,b,eq] using d
    | false =>
      exact ok.1.1.entry.unique_child a.label pi pj mi mj (by simpa [token,b,eq] using d)

theorem fork_space (ok : c.ChartSource s) (act : s.Available) (pool : PendingPool s)
    (cover : s.vl.Cover s.pool) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) : countIn s f ≤ 4 * (part c.base 0 s.pool).card := by
  obtain ⟨l,r,_⟩ := fork_ends ok.2.2.1 lx ly found
  rw [countIn,arm_names,List.length_append]
  have := arm_space ok act pool cover l
  have := arm_space ok act pool cover r
  omega

end

end NR53.Ordinary.HI
