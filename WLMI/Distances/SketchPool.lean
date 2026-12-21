import WLMI.Random.Shared
import WLMI.Scaling.LayerDigitCost
import WLMI.Distances.Refresh
import WLMI.Arrays.Permutation

/-!
# Linear tests of sums masked by fair bits

A query is a fixed additive map. The output of the decision procedure
is canonical whenever all the nonzero tests along its ideal trace succeed.
-/
noncomputable section
namespace WLMI.Sketch
open Finset Function Model Model.Build LV
variable {K D Q X : Type} [Field K] [DecidableEq K] [AddCommMonoid D]
  {n m r k l a b d t S h u : ℕ}

abbrev Sample (D : Type) (l : ℕ) := Fin l → D

def mask (f : Fin m → D) (j : Fin m → Fin S) (w : Bits S l) (i : Fin m) : Sample D l :=
  fun t => if w t (j i) then f i else 0

def summed (x : Fin m → Sample D l) := ∑ i, x i

def detects (L : D →+ K) (x : Sample D l) : Bool :=
  (List.finRange l).foldr (fun i c => if L (x i) = 0 then c else true) false

theorem detects_false {L : D →+ K} {x : Sample D l} :
    detects L x = false ↔ ∀ i, L (x i) = 0 := by
  have hh (s : List (Fin l)) :
      s.foldr (fun i c => if L (x i) = 0 then c else true) false = false ↔
      ∀ i ∈ s, L (x i) = 0 := by
    induction s with
    | nil => simp
    | cons i s ih =>
      by_cases h : L (x i) = 0
      · rw [List.foldr_cons,ite_eq_left h,ih]; simp [h]
      · simp [h]
  rw [detects,hh]; simp

omit [DecidableEq K] in
theorem entry (L : D →+ K) (f : Fin m → D) (j : Fin m → Fin S)
    (w : Bits S l) (t : Fin l) :
    L (summed (mask f j w) t) = ∑ i, if w t (j i) then L (f i) else 0 := by
  rw [summed,Finset.sum_apply,map_sum]
  apply sum_congr rfl; intro i _
  simp [mask,apply_ite L]

omit [DecidableEq K] in
theorem random_sum {A : Fin m → K} {j : Fin m → Fin S} (hj : Injective j)
    {i : Fin m} (hi : A i ≠ 0) :
    2*mass (fun w : Reduce.Mask S => (∑ g, if w (j g) then A g else 0) = 0) ≤
      Fintype.card (Reduce.Mask S) := by
  apply LV.half _ _ (Reduce.flip_inv (j i))
  intro w ha hb
  have ht (v : Reduce.Mask S) :
      (∑ g, if v (j g) then A g else 0) =
        (if v (j i) then A i else 0) + ∑ g ∈ univ.erase i, if v (j g) then A g else 0 :=
    (add_sum_erase _ _ (mem_univ i)).symm
  rw [ht] at ha hb
  have he : (∑ g ∈ univ.erase i, if Reduce.flipAt (j i) w (j g) then A g else 0) =
      ∑ g ∈ univ.erase i, if w (j g) then A g else 0 := by
    apply sum_congr rfl; intro g hg
    simp [Reduce.flipAt,hj.ne (mem_erase.mp hg).1]
  rw [he] at hb
  have h := add_right_cancel (ha.trans hb.symm)
  cases hw : w (j i) <;> simp [Reduce.flipAt,hw,hi,hi.symm] at h

theorem detection (L : D →+ K) (f : Fin m → D) (j : Fin m → Fin S) (hj : Injective j) :
    Likely (fun w : Bits S l =>
      (detects L (summed (mask f j w)) = true ↔ ∃ i, L (f i) ≠ 0)) 1 := by
  by_cases he : ∃ i, L (f i) ≠ 0
  · obtain ⟨i,hi⟩ := he
    have hb := missed _ (random_sum (j := j) (A := fun i => L (f i)) hj hi) l
    unfold Likely
    rw [one_mul]
    refine le_trans (Nat.mul_le_mul_left _ (mass_mono ?_)) hb
    intro w hw t
    have hn : detects L (summed (mask f j w)) = false := Bool.eq_false_iff.mpr
      (fun h => hw ⟨fun _ => ⟨i,hi⟩,fun _ => h⟩)
    exact (entry L f j w t).symm.trans (detects_false.mp hn t)
  · apply certain
    intro w
    have hx : ∀ i, L (f i) = 0 := fun i => by_contra fun h => he ⟨i,h⟩
    have hh : detects L (summed (mask f j w)) = false :=
      detects_false.mpr (fun t => by simp [entry,hx])
    simp [hh,he]

def First (P : Fin m → Prop) : Option (Fin m) → Prop
  | none => ∀ i, ¬P i
  | Option.some i => P i ∧ ∀ j, P j → i ≤ j

end WLMI.Sketch
end

/-! # Ordered search in a binary tree of masked sums -/
noncomputable section
namespace WLMI.Sketch
open Finset Function Model Model.Build LV
variable {K D Q X : Type} [Field K] [DecidableEq K] [AddCommMonoid D]
  {n m r k l a b d t S h u : ℕ}
open Fast Reduce

structure Interface (K D Q : Type) [Field K] [DecidableEq K] [AddCommMonoid D]
    (d t : ℕ) where
  L : Q → D →+ K
  plus : Build K (fun x : D × D => x.1 + x.2) d
  nil : Build K (fun _ : ℕ => (0 : D)) d
  test : Build K (fun x : Q × D => L x.1 x.2) t

structure Forest (I : Interface K D Q d t) (m l a b u : ℕ) where
  Data : Type
  load : (Fin m → Sample D l) → Data
  alter : Data → Fin m → Sample D l → Data
  agg : Data → Sample D l
  seek : Q → Data → Option (Fin m)
  set : ∀ v i z, alter (load v) i z = load (update v i z)
  sum : ∀ v, agg (load v) = summed v
  works : ∀ {S : ℕ} (v : Fin m → D) (j : Fin m → Fin S), Injective j → ∀ q,
    Likely (fun w : Bits S l =>
      First (fun i => I.L q (v i) ≠ 0) (seek q (load (mask v j w)))) (2*m-1)
  make : Build K load a
  change : Build K (fun z : Data × Fin m × Sample D l => alter z.1 z.2.1 z.2.2) b
  total : Build K agg 2
  lookup : Build K (fun z : Q × Data => seek z.1 z.2) u

variable (I : Interface K D Q d t) {a' b' u' : ℕ}

def Interface.zero (I : Interface K D Q d t) : Build K (fun _ : X => (0 : D)) (2+d) :=
  (atom .nzero).seq I.nil

def addCode : Build K (fun x : Sample D l × Sample D l => x.1 + x.2) (1+l*(d+40)) := by
  apply Build.limit
  · apply table
    apply Build.seq (q := I.plus)
      (f := fun z : (Sample D l × Sample D l) × Fin l => (z.1.1 z.2,z.1.2 z.2))
    scalar
  · ring_nf; omega

def detectCode : Build K (fun x : Q × Sample D l => detects (I.L x.1) x.2) (3+l*(t+40)) := by
  apply Build.limit
  · unfold detects
    apply Build.fold (g := fun (x : Q × Sample D l) i c => if I.L x.1 (x.2 i) = 0 then c else true)
    · exact atom .no
    · apply Build.cond
      · apply Build.seq (q := atom .test)
        apply Build.seq (q := I.test)
          (f := fun z : (Q × Sample D l) × Fin l × Bool => (z.1.1,z.1.2 z.2.1))
        scalar
      · scalar
      · exact atom .yes
  · norm_num; ring_nf; omega

def singleton : Forest I 1 l 8 4 (30+l*(t+40)) where
  Data := Sample D l
  load v := v 0
  alter _ _ z := z
  agg z := z
  seek q z := if detects (I.L q) z then Option.some 0 else none
  set := by intro v i z; have he : i = 0 := Subsingleton.elim _ _; simp [he]
  sum := by intro v; simp [summed]
  works := by
    intro S v j hj q
    apply (detection (I.L q) v j hj (l := l)).map
    intro w hw
    simp only [summed,Fin.sum_univ_one,Fin.exists_fin_one] at hw
    by_cases h : detects (I.L q) (mask v j w 0) = true
    · simp only [h,ite_true]; exact ⟨hw.mp h,fun _ _ => Fin.zero_le _⟩
    · simp only [ite_eq_right h]
      intro i
      rw [Subsingleton.elim i 0]
      exact mt hw.mpr h
  make := (Build.read (atom .copy) (atom (.index 0))).limit (by decide)
  change := (atom .snd).proj₂
  total := atom .copy
  lookup := (branch (detectCode I) (Build.some (atom (.index 0))) (atom .nil)).limit (by omega)

variable {I} (A : Forest I m l a b u) (B : Forest I n l a' b' u')

def Forest.limit (ha : a ≤ k) (hb : b ≤ h) (hu : u ≤ r) : Forest I m l k h r :=
  ⟨A.Data,A.load,A.alter,A.agg,A.seek,A.set,A.sum,A.works,A.make.limit ha,A.change.limit hb,
    A.total,A.lookup.limit hu⟩

abbrev Node := Sample D l × A.Data × B.Data

def node (x : A.Data) (y : B.Data) : Node A B := (A.agg x + B.agg y,x,y)

def buildNode (v : Fin (m+n) → Sample D l) := node A B (A.load (lo v)) (B.load (hi v))

def editNode (p : Node A B) (i : Fin (m+n)) (z : Sample D l) :=
  match finSumFinEquiv.symm i with
  | .inl j => node A B (A.alter p.2.1 j z) p.2.2
  | .inr j => node A B p.2.1 (B.alter p.2.2 j z)

def seekNode (q : Q) (p : Node A B) :=
  if detects (I.L q) (A.agg p.2.1) then (A.seek q p.2.1).map (Fin.castAdd n)
  else (B.seek q p.2.2).map (Fin.natAdd m)

theorem edit_set (v : Fin (m+n) → Sample D l) (i : Fin (m+n)) (z : Sample D l) :
    editNode A B (buildNode A B v) i z = buildNode A B (update v i z) := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
  cases j <;> simp only [editNode,buildNode,node,A.set,B.set,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,lo_set,hi_set,hi_lo,lo_hi,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]

theorem sum_node (v : Fin (m+n) → Sample D l) :
    (buildNode A B v).1 = summed v := by
  simp only [buildNode,node,A.sum,B.sum,summed,lo,hi]
  rw [Fin.sum_univ_add]

end WLMI.Sketch
end

/-! # Probability guarantee for a leftmost nonzero search -/
noncomputable section
namespace WLMI.Sketch
open Finset Function Model Model.Build LV
variable {K D Q X : Type} [Field K] [DecidableEq K] [AddCommMonoid D]
  {n m r k l a b d t S h u : ℕ}
open Fast Reduce
variable {I : Interface K D Q d t} {a' b' u' : ℕ}
  (A : Forest I m l a b u) (B : Forest I n l a' b' u')

theorem First.cast {P : Fin (m+n) → Prop} {p : Option (Fin m)}
    (hh : ∃ i, P (Fin.castAdd n i)) (hp : First (fun i => P (Fin.castAdd n i)) p) :
    First P (p.map (Fin.castAdd n)) := by
  obtain ⟨i,hi⟩ := hh
  cases p with
  | none => exact False.elim (hp _ hi)
  | some u =>
    refine ⟨hp.1,?_⟩
    intro j hj
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    cases b with
    | inl b => exact (hp.2 b hj : u.val ≤ b.val)
    | inr b =>
      change u.val ≤ m+b.val
      omega

theorem First.right {P : Fin (m+n) → Prop} {p : Option (Fin n)}
    (hh : ¬ ∃ i, P (Fin.castAdd n i)) (hp : First (fun i => P (Fin.natAdd m i)) p) :
    First P (p.map (Fin.natAdd m)) := by
  cases p with
  | none =>
    intro j hj
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    cases b with
    | inl b => exact hh ⟨b,hj⟩
    | inr b => exact hp b hj
  | some u =>
    refine ⟨hp.1,?_⟩
    intro j hj
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    cases b with
    | inl b => exact False.elim (hh ⟨b,hj⟩)
    | inr b => exact Nat.add_le_add_left (hp.2 b hj) m

theorem seek_ok (hm : 0 < m) (hn : 0 < n) (v : Fin (m+n) → D) (j : Fin (m+n) → Fin S)
    (hj : Injective j) (q : Q) :
    Likely (fun w : Bits S l => First (fun i => I.L q (v i) ≠ 0)
      (seekNode A B q (buildNode A B (mask v j w)))) (2*(m+n)-1) := by
  have hl : Injective (lo j) := fun i k h => Fin.castAdd_injective _ _ (hj h)
  have hr : Injective (hi j) := fun i k h => Fin.natAdd_injective _ _ (hj h)
  apply ((((detection (I.L q) (lo v) (lo j) hl).and
    (A.works (lo v) (lo j) hl q)).and (B.works (hi v) (hi j) hr q)).loosen (by omega)).map
  rintro w ⟨⟨he,ha⟩,hb⟩
  simp only [seekNode,buildNode,node,A.sum]
  split
  · rename_i h
    exact First.cast (he.mp h) ha
  · rename_i h
    exact First.right (mt he.mpr h) hb

end WLMI.Sketch
end

/-! # Costs of binary splitting, updating, and descending -/
noncomputable section
namespace WLMI.Sketch
open Finset Function Model Model.Build LV
variable {K D Q X : Type} [Field K] [DecidableEq K] [AddCommMonoid D]
  {n m r k l a b d t S h u : ℕ}
open Fast Reduce
section
variable {I : Interface K D Q d t} {a' b' u' : ℕ}
  (A : Forest I m l a b u) (B : Forest I n l a' b' u')

def nodeCode : Build K (fun p : A.Data × B.Data => node A B p.1 p.2) (40+l*(d+40)) :=
  ((((atom .fst).seq A.total).pair ((atom .snd).seq B.total)).seq (addCode I)
    |>.pair (atom .copy)).limit (by omega)

def buildCode : Build K (buildNode A B) (100+l*(d+40)+a+a'+(m+n)*20) := by
  apply limit
  · apply Build.seq (q := nodeCode A B)
      (f := fun v : Fin (m+n) → Sample D l => (A.load (lo v),B.load (hi v)))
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

abbrev Edit := Node A B × Fin (m+n) × Sample D l

def editCode : Build K (fun z : Edit A B => editNode A B z.1 z.2.1 z.2.2)
    (max b b' + 150+l*(d+40)) := by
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

def seekCode : Build K (fun z : Q × Node A B => seekNode A B z.1 z.2)
    (max u u' + 100+l*(t+40)) := by
  apply Build.limit
  · unfold seekNode
    apply branch
    · exact (pair (atom .fst) (((atom .snd).proj₂.proj₁).seq A.total)).seq (detectCode I)
    · exact mapO (g := fun _ i => Fin.castAdd n i)
        ((pair (atom .fst) (atom .snd).proj₂.proj₁).seq A.lookup) (frontCode (atom .snd) n)
    · exact mapO (g := fun _ i => Fin.natAdd m i)
        ((pair (atom .fst) (atom .snd).proj₂.proj₂).seq B.lookup) (backCode (atom .snd) m)
  · omega

def combine (hm : 0 < m) (hn : 0 < n) :
    Forest I (m+n) l (100+l*(d+40)+a+a'+(m+n)*20)
      (max b b' + 150+l*(d+40)) (max u u' + 100+l*(t+40)) :=
  ⟨Node A B, buildNode A B, editNode A B, Prod.fst,seekNode A B,edit_set A B,
    sum_node A B,seek_ok A B hm hn,buildCode A B,editCode A B,atom .fst,seekCode A B⟩

end

def cost (d l k : ℕ) := (200+l*(d+40))*(k+1)

def balanced (I : Interface K D Q d t) (l k : ℕ) (hp : 0 < m) (hm : m ≤ 2^k) :
    Forest I m l (cost d l k*m) (cost d l k) (cost t l k) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have h : m = 1 := by omega
    subst m
    apply (singleton (I := I)).limit <;> simp [cost] <;> omega
  | succ k ih =>
    by_cases h : m = 1
    · subst m
      apply (singleton (I := I)).limit <;> unfold cost <;> ring_nf <;> omega
    · rw [pow_succ] at hm
      let c := m/2
      let e := m-c
      have ec : 0 < c := by unfold c; omega
      have ee : 0 < e := by unfold e c; omega
      have hc : c ≤ 2^k := by unfold c; omega
      have he : e ≤ 2^k := by unfold e c; omega
      have hx : m = c+e := by unfold e c; omega
      let p := combine (ih ec hc) (ih ee he) ec ee
      rw [hx]
      apply p.limit
      · have hx' : l*(d+40) ≤ c*(l*(d+40)) := Nat.le_mul_of_pos_left _ ec
        unfold cost; ring_nf at hx' ⊢; omega
      · rw [max_self]; unfold cost; ring_nf; omega
      · rw [max_self]; unfold cost; ring_nf; omega

end WLMI.Sketch
end

/-! # Search and deletion with priorities on the original indices -/
noncomputable section
namespace WLMI.Sketch
open Finset Function Model Model.Build LV
variable {K D Q X : Type} [Field K] [DecidableEq K] [AddCommMonoid D]
  {n m r k l a b d t S h u : ℕ}
open Fast Reduce
variable {I : Interface K D Q d t} {a' b' u' : ℕ}
  (A : Forest I m l a b u) (B : Forest I n l a' b' u')
open WLMI.Ordering
variable {Y : Type} [LinearOrder Y]

def Best (key : Fin m → Y) (P : Fin m → Prop) : Option (Fin m) → Prop
  | none => ∀ i, ¬P i
  | Option.some i => P i ∧ ∀ j, P j → key i ≤ key j

theorem Best.unique {key : Fin m → Y} (hk : Injective key) {P : Fin m → Prop}
    {i j : Option (Fin m)} (hi : Best key P i) (hj : Best key P j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact False.elim (hi _ hj.1)
  · exact False.elim (hj _ hi.1)
  · exact congrArg Option.some (hk (le_antisymm (hi.2 _ hj.1) (hj.2 _ hi.1)))

theorem First.best {key : Fin m → Y} {P : Fin m → Prop} {p : Perm m}
    (hp : Ordering.Correct p) (hk : Monotone (fun i => key (p.1 i))) {i : Option (Fin m)}
    (h : First (fun i => P (p.1 i)) i) : Best key P (i.map p.1) := by
  cases i with
  | none =>
    intro j
    obtain ⟨i,rfl⟩ := hp.onto j
    exact h _
  | some i =>
    refine ⟨h.1,fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := hp.onto j
    exact hk (h.2 _ hj)

abbrev Pool := Perm m × A.Data

def load (hm : m ≤ S) (w : Bits S l) (p : Perm m) (v : Fin m → D) : Pool A :=
  (p,A.load (mask (fun i => v (p.1 i)) (Fin.castLE hm) w))

def erase (z : Pool A) (i : Fin m) : Pool A := (z.1,A.alter z.2 (z.1.2 i) 0)

def pick (z : Pool A) (q : Q) : Option (Fin m) :=
  (A.seek q z.2).map z.1.1

theorem erase_eq (hm : m ≤ S) (w : Bits S l) {p : Perm m} (hp : Ordering.Correct p)
    (v : Fin m → D) (i : Fin m) :
    erase A (load A hm w p v) i = load A hm w p (update v i 0) := by
  simp only [load,erase,A.set]
  congr 2
  funext j k
  by_cases he : j = p.2 i
  · simp [he,mask,hp.atIndex i]
  · have hn : p.1 j ≠ i := fun hc => he ((hp.pos j).symm.trans (congrArg p.2 hc))
    simp [mask,he,hn]

theorem pick_ok (hm : m ≤ S) {p : Perm m} (hp : Ordering.Correct p)
    {key : Fin m → Y} (hk : Monotone (fun i => key (p.1 i))) (v : Fin m → D) (q : Q) :
    Likely (fun w : Bits S l =>
      Best key (fun i => I.L q (v i) ≠ 0) (pick A (load A hm w p v) q)) (2*m-1) := by
  apply (A.works (fun i => v (p.1 i)) (Fin.castLE hm) (Fin.castLE_injective hm) q).map
  intro w h
  exact First.best hp hk h

def castCode (hm : m ≤ S) (hs : 0 < S) : Build K (@Fin.castLE m S hm) 20 := by
  apply Build.limit
  · apply equal (f := fun i : Fin m => (MM.inside S i.val).getD ⟨0,hs⟩)
    · exact getD ((atom .val).seq (atom (.inside S))) (atom (.index _))
    · intro i
      simp [MM.inside,i.isLt.trans_le hm,Fin.castLE]
  · decide

abbrev LoadIn (m S l : ℕ) (D : Type) := Bits S l × Perm m × (Fin m → D)

def loadCode (hm : m ≤ S) (hs : 0 < S) :
    Build K (fun z : LoadIn m S l D => load A hm z.1 z.2.1 z.2.2)
      (20+a+m*(10+l*(d+100))) := by
  apply Build.limit
  · unfold load mask
    apply pair
    · scalar
    · apply Build.seq (q := A.make)
      apply table; apply table; apply branch
      · apply Build.read
        · scalar
        · exact (proj₂ (atom .fst)).seq (castCode hm hs)
      · scalar
      · exact I.zero
  · have ht := Nat.mul_le_mul_left (m*l) (show max 28 (2+d) ≤ d+30 by omega)
    ring_nf at ht ⊢; omega

def eraseCode : Build K (fun z : Pool A × Fin m => erase A z.1 z.2)
    (60+b+l*(d+5)) := by
  apply Build.limit
  · unfold erase
    apply pair
    · scalar
    · apply Build.seq (q := A.change)
        (f := fun z : Pool A × Fin m => (z.1.2,z.1.1.2 z.2,(0 : Sample D l)))
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply table; exact I.zero
  · ring_nf; omega

def pickCode : Build K (fun z : Pool A × Q => pick A z.1 z.2) (40+u) := by
  apply Build.limit
  · unfold pick
    apply mapO (g := fun (z : Pool A × Q) i => z.1.1.1 i)
    · exact (pair (atom .snd) (atom .fst).proj₂).seq A.lookup
    · scalar
  · omega

end WLMI.Sketch
end
