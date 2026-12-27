import WLMI.WeightBits.Bridge
import WLMI.History.Policy
import WLMI.Ingest

/-!
# A concrete resource policy for the raw interpreter

The state stores a common denominator for all real leaves and an exponent
bound for every nonfield scalar. It need only grow on the last paid tick
of an actual instruction. Products, projections, arrays, stacks and control
flow preserve the state at zero additional height cost.
-/

noncomputable section
namespace WLMI.WeightBits
open Twin

structure State (k : ℕ) where
  den : ℕ
  bound : ℕ
  pos : 0 < den
  small : den ≤ 2^bound
  base : k ≤ bound

variable {k m n r : ℕ} {s t u : State k}

structure Ext (s : State k) (n : ℕ) (t : State k) : Prop where
  growth : t.bound ≤ s.bound + n*(k+2)
  rescale : ∃ e j : ℕ, t.den = s.den * e ∧ e ≤ 2^j ∧ t.bound = s.bound + j

theorem Ext.refl (s : State k) : Ext s 0 s :=
  ⟨by simp,1,0,by simp⟩

theorem Ext.trans (h : Ext s m t) (g : Ext t n u) : Ext s (m+n) u := by
  refine ⟨?_,?_⟩
  · have := h.growth
    have := g.growth
    rw [Nat.add_mul]
    omega
  · obtain ⟨a,i,ha,hi,hi'⟩ := h.rescale
    obtain ⟨e,j,he,hj,hj'⟩ := g.rescale
    exact ⟨a*e,i+j,by rw [he,ha,Nat.mul_assoc],
      by rw [Nat.pow_add]; exact Nat.mul_le_mul hi hj,
      by rw [hj',hi',Nat.add_assoc]⟩

theorem Ext.more (h : Ext s n t) (hn : n ≤ m) : Ext s m t :=
  ⟨h.growth.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _), h.rescale⟩

theorem Ext.mono {x : History.V} (h : Ext s n t) (hx : Covered s.den s.bound x) :
    Covered t.den t.bound x := by
  obtain ⟨e,j,hd,he,hb⟩ := h.rescale
  rw [hd,hb]
  exact hx.scale he

def policy (k : ℕ) : History.Policy (State k) where
  Good s := Covered s.den s.bound
  Ext := Ext
  Static n := n ≤ 2^k
  Safe := Safe k
  refl := Ext.refl
  trans := Ext.trans
  more := Ext.more
  mono := Ext.mono
  nat := fun {s _ _} hn hi =>
    .nat (hi.le.trans (hn.trans (Nat.pow_le_pow_right (by decide) s.base)))
  prod := Covered.prod
  fst := Covered.fst
  snd := Covered.snd
  inl := Covered.out_left
  inr := Covered.out_right
  some := Covered.maybe
  empty := .empty
  full := Covered.full
  items := Covered.items
  stack := Covered.stack
  array := Covered.array
  step := by
    intro s op x hx hs
    obtain ⟨e,he,hk,hy⟩ := step s.pos s.small hx hs
    have hle : e ≤ 2^(k+2) := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hd : s.den * e ≤ 2^(s.bound+(k+2)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul s.small hle
    let t : State k := ⟨s.den*e,s.bound+(k+2),Nat.mul_pos s.pos he,hd,by omega⟩
    exact ⟨t,⟨by simp [t],e,k+2,rfl,hle,rfl⟩,hy⟩

def bits (x : ℚ) := x.num.natAbs.log2 + 1 + (x.den.log2 + 1)

private theorem magnitude (a : ℕ) : a ≤ 2^(a.log2 + 1) := by
  by_cases ha : a = 0
  · exact ha ▸ Nat.zero_le _
  · exact ((Nat.log2_lt ha).mp (Nat.lt_succ_self _)).le

theorem height_bits (x : ℚ) : Height x (bits x) :=
  ⟨(magnitude x.num.natAbs).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
   (magnitude x.den).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩

def input (A B : Tab ℚ r n) (w : Fin n → ℚ) : Input ℚ r n := (A,B,fun i => (w i : ℝ))

def weightBits (w : Fin n → ℚ) : ℕ := ((List.ofFn w).map bits).sum

theorem input_common (w : Fin n → ℚ) : Common (List.ofFn w) (weightBits w) :=
  Common.of_budgets (List.ofFn w) bits fun x _ => height_bits x

def initial (k : ℕ) (w : Fin n → ℚ) : State k where
  den := (input_common w).choose
  bound := k + weightBits w
  pos := (input_common w).choose_spec.1
  small := (input_common w).choose_spec.2.1.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  base := Nat.le_add_right ..

theorem initial_bound (k : ℕ) (w : Fin n → ℚ) :
    (initial k w).bound = k + weightBits w := rfl

theorem input_good (k : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    (policy k).Good (initial k w) (inputValue (input A B w)) := by
  refine Covered.prod (.array fun _ => .array fun _ => .field)
    (.prod (.array fun _ => .array fun _ => .field) (.array fun i => .real ?_))
  refine ⟨w i,rfl,?_⟩
  exact ((input_common w).choose_spec.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).mono
    (Nat.le_add_left ..)

theorem load_good (k : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    (policy k).Good (initial k w) (Ingest.load (input A B w)).eval.1 := by
  rw [Ingest.load_eval]
  exact input_good k A B w

theorem tape_good (s : State k) (D : Draw) (a : D.Space) :
    (policy k).Good s (D.load a) := by
  change Covered s.den s.bound _
  induction D with
  | empty => exact .unit
  | fair => exact .bit
  | pair _ _ ih ik => exact .prod (ih a.1) (ik a.2)
  | array _ _ ih => exact .array fun i => ih (a i)

theorem start_good (k : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) (D : Draw) (a : D.Space) :
    (policy k).Good (initial k w) (.prod (inputValue (input A B w)) (D.load a)) :=
  (policy k).prod (input_good k A B w) (tape_good _ D a)

theorem loaded_good (k : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) (D : Draw) (a : D.Space) :
    (policy k).Good (initial k w)
      (.prod (Ingest.load (input A B w)).eval.1 (D.sample a).eval.1) := by
  rw [Ingest.load_eval,Draw.sample_eval]
  exact start_good k A B w D a

end WLMI.WeightBits
