import WLMI.Fallback.Costs
import WLMI.Fallback.TraceCost
import WLMI.Reduction.Sort
import WLMI.Algebra.Inverse

/-!
# Persistent comparison tournaments

Every internal node stores a single winning key and the handles of its two
children. An update allocates only the search path. The operation laws and
the cost of the finite code are proved together.
-/
noncomputable section
namespace WLMI.Fast
open Model Model.Build Function

variable {K X : Type} [Field K] [DecidableEq K] {m n t a b : ℕ}

structure TreeCost (K X : Type) [Field K] [DecidableEq K] (n t a : ℕ) where
  Data : Type
  load : (Fin n → Cand X) → Data
  alter : Data → Fin n → Cand X → Data
  win : Data → Cand X
  set : ∀ v i z, alter (load v) i z = load (update v i z)
  member : ∀ {v z}, win (load v) = some z → ∃ i, v i = some z
  lower : ∀ {v : Fin n → Cand X} {i z}, v i = some z → ∃ u, win (load v) = some u ∧ u.1 ≤ z.1
  make : Build K load t
  change : Build K (fun x : Data × Fin n × Cand X => alter x.1 x.2.1 x.2.2) a
  best : Build K win 2

def TreeCost.limit (A : TreeCost K X n t a) {u : ℕ} (ht : t ≤ u) (ha : a ≤ b) :
    TreeCost K X n u b :=
  ⟨A.Data,A.load,A.alter,A.win,A.set,A.member,A.lower,A.make.limit ht,A.change.limit ha,A.best⟩

def singleton : TreeCost K X 1 8 4 where
  Data := Cand X
  load v := v 0
  alter _ _ z := z
  win z := z
  set := by intro v i z; have he : i = 0 := Subsingleton.elim _ _; simp [he]
  member := fun h => ⟨0,h⟩
  lower := by
    intro v i z h
    have he : i = 0 := Subsingleton.elim _ _
    exact ⟨z,he ▸ h,le_rfl⟩
  make := (Build.read (atom .copy) (atom (.index 0))).limit (by decide)
  change := (atom .snd).proj₂
  best := atom .copy

def lo (v : Fin (m+n) → X) : Fin m → X := fun i => v (Fin.castAdd n i)
def hi (v : Fin (m+n) → X) : Fin n → X := fun j => v (Fin.natAdd m j)

theorem lo_set (v : Fin (m+n) → X) (i : Fin m) (z : X) :
    lo (update v (Fin.castAdd n i) z) = update (lo v) i z := by
  funext j
  simp [lo,update_apply]

theorem hi_set (v : Fin (m+n) → X) (i : Fin n) (z : X) :
    hi (update v (Fin.natAdd m i) z) = update (hi v) i z := by
  funext j
  simp [hi,update_apply]

theorem lo_hi (v : Fin (m+n) → X) (i : Fin n) (z : X) :
    lo (update v (Fin.natAdd m i) z) = lo v := by
  funext j
  have h : Fin.castAdd n j ≠ Fin.natAdd m i := fun he => by
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  simp [lo,h]

theorem hi_lo (v : Fin (m+n) → X) (i : Fin m) (z : X) :
    hi (update v (Fin.castAdd n i) z) = hi v := by
  funext j
  have h : Fin.natAdd m j ≠ Fin.castAdd n i := fun he => by
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  simp [hi,h]

variable {u : ℕ} (A : TreeCost K X m t a) (B : TreeCost K X n u b)

abbrev Node := Cand X × A.Data × B.Data

def node (x : A.Data) (y : B.Data) : Node A B :=
  (better (A.win x) (B.win y),x,y)

def buildNode (v : Fin (m+n) → Cand X) := node A B (A.load (lo v)) (B.load (hi v))

def editNode (p : Node A B) (i : Fin (m+n)) (z : Cand X) :=
  match finSumFinEquiv.symm i with
  | .inl j => node A B (A.alter p.2.1 j z) p.2.2
  | .inr j => node A B p.2.1 (B.alter p.2.2 j z)

theorem edit_set (v : Fin (m+n) → Cand X) (i : Fin (m+n)) (z : Cand X) :
    editNode A B (buildNode A B v) i z = buildNode A B (update v i z) := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j <;> simp only [editNode,buildNode,node,A.set,B.set,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,lo_set,hi_set,hi_lo,lo_hi,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]

theorem node_mem {v : Fin (m+n) → Cand X} {z : Key × X}
    (h : (buildNode A B v).1 = some z) : ∃ i, v i = some z := by
  rcases better_mem h with he|he
  · obtain ⟨i,hi⟩ := A.member he; exact ⟨_,hi⟩
  · obtain ⟨j,hj⟩ := B.member he; exact ⟨_,hj⟩

theorem node_le {v : Fin (m+n) → Cand X} {i : Fin (m+n)} {z : Key × X}
    (h : v i = some z) : ∃ u, (buildNode A B v).1 = some u ∧ u.1 ≤ z.1 := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j with
  | inl j =>
    obtain ⟨y,hy,hl⟩ := A.lower (v := lo v) (i := j) h
    obtain ⟨e,he,he'⟩ := better_le (y := B.win (B.load (hi v))) (.inl hy)
    exact ⟨e,he,he'.trans hl⟩
  | inr j =>
    obtain ⟨y,hy,hl⟩ := B.lower (v := hi v) (i := j) h
    obtain ⟨e,he,he'⟩ := better_le (x := A.win (A.load (lo v))) (.inr hy)
    exact ⟨e,he,he'.trans hl⟩

end WLMI.Fast
end

/-!
# A factored priority queue for the two-sided exchange graph

Only the source minima grow. At the target end each row is deleted at
most once per column, so a balanced tournament suffices. Ties are allowed.
-/
noncomputable section
namespace WLMI.Fast
open Function
variable {K : Type} [Field K] [DecidableEq K] {r n t a : ℕ}
  (H : TreeCost K (Fin r) r t a)

abbrev Cache (n : ℕ) := (Fin n → Cand (Fin r)) × (Fin n → H.Data)

def target (B : Tab K r n) (y : Wt r) (db : Dist r) (e : Fin n) (j : Fin r) :
    Cand (Fin r) :=
  if db j = none then if B j e = 0 then none else some (price (y j),j) else none

def prepare (S : Pair K r n) (p : Prices r) (d : Tree r n) : Cache H n :=
  (atColumn S.1.1 p.1 d.1, fun e => H.load (target S.2.1 p.2 d.2.1 e))

def revise (S : Pair K r n) (p : Prices r) (d' : Tree r n) (c : Cache H n)
    (u j : Fin r) : Cache H n :=
  (fun e => better (offerA S.1.1 p.1 d'.1 e u) (c.1 e),
   fun e => H.alter (c.2 e) j none)

def combineAt (w : Wt n) (c : Cache H n) (e : Fin n) : Cand (Edge r n) :=
  (c.1 e).bind fun x => (H.win (c.2 e)).map fun y =>
    (x.1 + (y.1 - bid (w e)),y.2,x.2,e)

def pick (w : Wt n) (c : Cache H n) := scan (combineAt H w c)

structure Accurate (S : Pair K r n) (p : Prices r) (d : Tree r n) (c : Cache H n) : Prop where
  member : ∀ {e z}, c.1 e = some z → ∃ i, offerA S.1.1 p.1 d.1 e i = some z
  lower : ∀ {e i z}, offerA S.1.1 p.1 d.1 e i = some z →
    ∃ u, c.1 e = some u ∧ u.1 ≤ z.1
  tree : ∀ e, c.2 e = H.load (target S.2.1 p.2 d.2.1 e)

theorem prepared (S : Pair K r n) (p : Prices r) (d : Tree r n) :
    Accurate H S p d (prepare H S p d) :=
  ⟨fun h => scan_mem h, fun h => scan_le h, fun _ => rfl⟩

variable {H} {S : Pair K r n} {p : Prices r} {d : Tree r n} {c : Cache H n}
  {w : Wt n} {i j u : Fin r} {e : Fin n} {s : Key}

theorem Accurate.revised (h : Accurate H S p d c) (hu : d.1 u = none) :
    Accurate H S p (extend d j s i e u) (revise H S p (extend d j s i e u) c u j) := by
  constructor
  · intro f z hz
    rcases better_mem hz with h'|h'
    · exact ⟨u,h'⟩
    obtain ⟨v,hv⟩ := h.member h'
    by_cases he : v = u
    · simp [offerA,he,hu] at hv
    · exact ⟨v, by simpa [offerA,extend,he] using hv⟩
  · intro f v z hz
    dsimp only [revise]
    by_cases he : v = u
    · subst v; exact better_le (.inl hz)
    · have hz' : offerA S.1.1 p.1 d.1 f v = some z := by
        simpa [offerA,extend,he] using hz
      obtain ⟨b,hb,hl⟩ := h.lower hz'
      obtain ⟨x,hx,hx'⟩ := better_le
        (x := offerA S.1.1 p.1 (extend d j s i e u).1 f u) (.inr hb)
      exact ⟨x,hx,hx'.trans hl⟩
  · intro f
    dsimp only [revise]
    rw [h.tree,H.set]
    congr 1
    funext v
    by_cases he : v = j <;> simp [target,extend,setB,he]

theorem Accurate.mem (h : Accurate H S p d c) {z : Key × Edge r n}
    (hp : pick H w c = some z) : OpenEdge S w p d z := by
  obtain ⟨f,hf⟩ := scan_mem hp
  unfold combineAt at hf
  rw [h.tree] at hf
  obtain ⟨x,hx,hx'⟩ := Option.bind_eq_some_iff.mp hf
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx'
  obtain ⟨v,hv⟩ := H.member hy
  unfold target at hv
  split at hv
  · rename_i hv'
    split at hv
    · contradiction
    rename_i hb
    cases hv
    obtain ⟨i,hi⟩ := h.member hx
    unfold offerA at hi
    split at hi
    · contradiction
    rename_i ha
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨⟨ha,hb⟩,hv',t,ht,add_assoc ..⟩
  · contradiction

theorem Accurate.le (h : Accurate H S p d c) (ha : Arc S i j e)
    (hi : d.1 i = some s) (hj : d.2.1 j = none) :
    ∃ z, pick H w c = some z ∧ z.1 ≤ s + slack w p i j e := by
  have hx : offerA S.1.1 p.1 d.1 e i = some (s + price (p.1 i),i) := by
    simp [offerA,ha.1,hi]
  obtain ⟨x,hx',hl⟩ := h.lower hx
  have hy : target S.2.1 p.2 d.2.1 e j = some (price (p.2 j),j) := by
    simp [target,hj,ha.2]
  obtain ⟨y,hy',hl'⟩ := H.lower hy
  have he : combineAt H w c e = some (x.1 + (y.1 - bid (w e)),y.2,x.2,e) := by
    simp [combineAt,hx',h.tree,hy']
  obtain ⟨z,hz,hz'⟩ := scan_le he
  refine ⟨z,hz,hz'.trans ?_⟩
  rw [slack,← add_assoc]
  exact add_le_add hl (sub_le_sub_right hl' _)

theorem Accurate.chosen (h : Accurate H S p d c) {z : Key × Edge r n}
    (hp : pick H w c = some z) : Cheapest S w p d z := by
  refine ⟨h.mem hp,?_⟩
  intro i j e s ha hi hj
  obtain ⟨v,hv,hl⟩ := h.le (w := w) ha hi hj
  rwa [← Option.some.inj (hp.symm.trans hv)] at hl

theorem Accurate.empty (h : Accurate H S p d c) (hp : pick H w c = none) :
    cheapest S w p d = none := by
  cases hc : cheapest S w p d with
  | none => rfl
  | some v =>
    obtain ⟨ha,hj,s,hi,_⟩ := cheapest_mem hc
    obtain ⟨z,hz,_⟩ := h.le (w := w) ha hi hj
    rw [hp] at hz; contradiction

end WLMI.Fast
end

/-! # Label-setting search with cached frontiers -/
noncomputable section
namespace WLMI.Fast
open Cert
variable {K : Type} [Field K] [DecidableEq K] {r n t a : ℕ}
  (H : TreeCost K (Fin r) r t a)

abbrev Saved (n : ℕ) := Tree r n × Cache H n
abbrev Result (n : ℕ) := Saved H n ⊕ Response r n

def grow (S : Pair K r n) (p : Prices r) (x : Saved H n) (v : Key × Edge r n) (u : Fin r) :
    Saved H n :=
  let d' := extend x.1 v.2.1 v.1 v.2.2.1 v.2.2.2 u
  (d',revise H S p d' x.2 u v.2.1)

def hit (S : Pair K r n) (p : Prices r) (x : Saved H n) (v : Key × Edge r n) :
    Result H n :=
  match S.2.2 v.2.1 with
  | none => .inr (.inr (v.2.1,(setB x.1 v.2.1 v.1 v.2.2.1 v.2.2.2).2.2,
      realPrices (liftPrices p x.1 v.1)))
  | some g => .inl (grow H S p x v ((locate S.1.2 g).getD v.2.1))

def update (S : Pair K r n) (w : Wt n) (p : Prices r) (x : Saved H n) : Result H n :=
  match pick H w x.2 with
  | none => .inr (.inl (cut x.1))
  | some v => hit H S p x v

def start (S : Pair K r n) (p : Prices r) : Saved H n :=
  let d := initial S.1.2
  (d,prepare H S p d)

def search (S : Pair K r n) (w : Wt n) (p : Prices r) : Response r n :=
  (loop (update H S w p) (r+1) (start H S p)).getD (.inl p)

def Invariant (S : Pair K r n) (w : Wt n) (p : Prices r) (x : Saved H n) : Prop :=
  SearchOK S w p x.1 ∧ Accurate H S p x.1 x.2

variable {S : Pair K r n} {p : Prices r} {w : Wt n}
  {D F : Tab K r n} {l m : ℝ}

end WLMI.Fast
end

/-! # Code for logarithmic point updates to a tournament -/
noncomputable section
namespace WLMI.Fast
open Model Model.Build Reduce
variable {K X : Type} [Field K] [DecidableEq K] {m n t u a b : ℕ}
  (A : TreeCost K X m t a) (B : TreeCost K X n u b)

def nodeCode : Build K (fun p : A.Data × B.Data => node A B p.1 p.2) 120 :=
  ((((atom .fst).seq A.best).pair ((atom .snd).seq B.best)).seq bestOfTwo
    |>.pair (atom .copy)).limit (by decide)

def buildCode : Build K (buildNode A B) (130+t+u+(m+n)*20) := by
  apply limit
  · apply Build.seq (q := nodeCode A B)
      (f := fun v : Fin (m+n) → Cand X => (A.load (lo v),B.load (hi v)))
    apply pair
    · apply Build.seq (q := A.make) (f := lo)
      apply table; unfold lo; apply Build.read
      · scalar
      · apply frontCode; scalar
    · apply Build.seq (q := B.make) (f := hi)
      apply table; unfold hi; apply Build.read
      · scalar
      · apply backCode; scalar
  · ring_nf; omega

abbrev Edit := Node A B × Fin (m+n) × Cand X

def editCode : Build K (fun z : Edit A B => editNode A B z.1 z.2.1 z.2.2)
    (max a b + 200) := by
  apply limit
  · refine' (casesS (K := K) (p := fun z : Edit A B =>
        (finSumFinEquiv (m := m) (n := n)).symm z.2.1)
      (f := fun z i => node A B (A.alter z.1.2.1 i z.2.2) z.1.2.2)
      (g := fun z i => node A B z.1.2.1 (B.alter z.1.2.2 i z.2.2)) _ _ _).equal _
    rotate_left 3
    · apply sepCode; scalar
    · apply Build.seq (q := nodeCode A B)
        (f := fun z : Edit A B × Fin m => (A.alter z.1.1.2.1 z.2 z.1.2.2,z.1.1.2.2))
      apply pair
      · apply Build.seq (q := A.change)
          (f := fun z : Edit A B × Fin m => (z.1.1.2.1,z.2,z.1.2.2)); scalar
      · scalar
    · apply Build.seq (q := nodeCode A B)
        (f := fun z : Edit A B × Fin n => (z.1.1.2.1,B.alter z.1.1.2.2 z.2 z.1.2.2))
      apply pair
      · scalar
      · apply Build.seq (q := B.change)
          (f := fun z : Edit A B × Fin n => (z.1.1.2.2,z.2,z.1.2.2)); scalar
    · intro z; unfold editNode
      cases (finSumFinEquiv (m := m) (n := n)).symm z.2.1 <;> rfl
  · omega

def combine : TreeCost K X (m+n) (130+t+u+(m+n)*20) (max a b + 200) :=
  ⟨Node A B, buildNode A B, editNode A B, Prod.fst, edit_set A B,
    node_mem A B,node_le A B,buildCode A B,editCode A B,atom .fst⟩

def selector {m : ℕ} (k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    TreeCost K X m (200*(k+1)*m) (200*(k+1)) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have h : m = 1 := by omega
    subst m
    exact singleton.limit (by decide) (by decide)
  | succ k ih =>
    by_cases h : m = 1
    · subst m
      exact singleton.limit (by simp; omega) (by omega)
    · rw [pow_succ] at hm
      let l := m/2
      let r := m-l
      have el : 0 < l := by unfold l; omega
      have er : 0 < r := by unfold r l; omega
      have hl : l ≤ 2^k := by unfold l; omega
      have hr : r ≤ 2^k := by unfold r l; omega
      have he : m = l+r := by unfold r l; omega
      let p := combine (ih el hl) (ih er hr)
      rw [he]
      apply p.limit
      · ring_nf; omega
      · omega

end WLMI.Fast
end

/-! # The tournament tree for weighted search -/
noncomputable section
namespace WLMI.Fast
open Model Model.Build Cert
variable {K : Type} [Field K] [DecidableEq K] {r n t a : ℕ}
  (H : TreeCost K (Fin r) r t a)

def heap (K : Type) [Field K] [DecidableEq K] {r : ℕ} (hr : 0 < r) :=
  selector (K := K) (X := Fin r) (Nat.clog 2 r) hr (Nat.le_pow_clog (by decide) _)

end WLMI.Fast
end

/-!
# Simultaneous execution of all pivots of a path

First follow the predecessor pointers using only the two arrays of labels.
The net row operator is uniquely determined by the new labels and by
the untouched free columns of the identity. This characterization does
not require genericity or a nonzero characteristic.
-/
noncomputable section
namespace WLMI.Fast
open Function Gauss Finset
variable {K : Type} [Field K] {r n : ℕ}
  {A D F : Tab K r n} {S : Pair K r n} {w : Wt n}
  {i j u v : Fin r} {e f : Fin n} {q : KP r} {l m : ℝ} {pr : Prev r n} {k : ℕ}

def elementary (A : Tab K r n) (i : Fin r) (e : Fin n) : Sq K r :=
  fun u v => if u = i then (if i = v then 1 else 0) / A i e
    else (if u = v then 1 else 0) - A u e * ((if i = v then 1 else 0) / A i e)

theorem elementary_mul (A : Tab K r n) (i : Fin r) (e : Fin n) :
    elementary A i e * (Matrix.of A) = (Matrix.of (pivot A i e)) := by
  ext u f
  have h : ∑ v : Fin r, (((if i = v then (1 : K) else 0) / A i e) * A v f) =
      A i f / A i e := by
    simp [div_eq_mul_inv,mul_comm]
  by_cases he : u = i
  · simpa only [Matrix.mul_apply,Matrix.of_apply,elementary,he,ite_true,pivot] using h
  · simp only [Matrix.mul_apply,Matrix.of_apply,elementary,ite_eq_right he,sub_mul,mul_assoc,sum_sub_distrib,
      ← mul_sum,h,pivot]
    simp [ite_mul]

theorem elementary_unit (A : Tab K r n) (e : Fin n) (h : v ≠ i) :
    UnitAt (elementary A i e) v := by
  intro j
  by_cases he : j = i <;> simp [elementary,he,h.symm]

abbrev Labels (r n : ℕ) := Lab r n × Lab r n

def tags (S : Pair K r n) : Labels r n := (S.1.2,S.2.2)

def Net (A : Tab K r n) (p : Side K r n) (free : Fin r → Prop) :=
  ∃ M : Sq K r, M * (Matrix.of A) = (Matrix.of p.1) ∧
    ∀ z, p.2 z = none → free z ∧ UnitAt M z

theorem Net.one_step {p : Side K r n} {free free' : Fin r → Prop}
    (h : Net (pivot A i e) p free') (hsub : ∀ z, free' z → z ≠ i ∧ free z) :
    Net A p free := by
  obtain ⟨M,hM,hu⟩ := h
  refine ⟨M * elementary A i e,by rw [Matrix.mul_assoc,elementary_mul,hM],?_⟩
  intro z hz
  obtain ⟨hf,hm⟩ := hu z hz
  obtain ⟨hi,hf'⟩ := hsub z hf
  exact ⟨hf',fun j => ((elementary_unit A e hi).mul M j).trans (hm j)⟩

theorem Net.last (a : Lab r n) (i : Fin r) (e : Fin n)
    {free : Fin r → Prop} (h : ∀ z, z ≠ i → a z = none → free z) :
    Net A (pivot A i e,Function.update a i (some e)) free := by
  refine ⟨_,elementary_mul A i e,?_⟩
  intro z hz
  have hi : z ≠ i := by rintro rfl; simp at hz
  exact ⟨h z hi (by simpa [hi] using hz), elementary_unit _ _ hi⟩

end WLMI.Fast
end

/-! # Rebuilding both dictionaries with a single inverse per side -/
noncomputable section
namespace WLMI.Fast
open Gauss Cert
variable {K : Type} [Field K] {r n : ℕ}
  {A D F : Tab K r n} {w : Wt n} {S : Pair K r n}

def dress (A : Tab K r n) (a : Lab r n) : Sq K r :=
  fun i j => ((a j).map fun e => A i e).getD (if i = j then 1 else 0)

theorem Net.left_inv {p : Side K r n} {free : Fin r → Prop}
    (h : Net A p free) (hb : Basic p.1 p.2) :
    ∃ M : Sq K r, M * dress A p.2 = 1 ∧ M * Matrix.of A = Matrix.of p.1 := by
  obtain ⟨M,hM,hu⟩ := h
  refine ⟨M,?_,hM⟩
  ext i j
  rw [Matrix.one_apply]
  cases hj : p.2 j with
  | none =>
    have hcol : UnitAt (dress A p.2) j := by intro k; simp [dress,hj]
    rw [hcol.mul]
    exact (hu j hj).2 i
  | some e =>
    have he := congrArg (fun B : Mat K r n => B i e) hM
    simp only [Matrix.mul_apply,Matrix.of_apply] at he
    simpa only [Matrix.mul_apply,dress,hj,Option.map_some,Option.getD_some] using
      he.trans (hb _ _ hj i)

variable [DecidableEq K] {t a b : ℕ}
  (E : Rect K r r b) (H : TreeCost K (Fin r) r t a)

def refresh (A : Tab K r n) (lab : Lab r n) : Side K r n :=
  (MM.mul (E.inv (dress A lab)) A, lab)

end WLMI.Fast
end
