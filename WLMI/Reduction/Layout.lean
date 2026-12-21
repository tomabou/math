import WLMI.Reduction.Gate
import WLMI.Algebra.Padding
import WLMI.Fallback.SolverCost
import WLMI.Random.Shared
import WLMI.Reduction.Sort

/-!
# Streaming a sequence of vectors through an elimination matrix

The state contains a projection P and a label for each retired row.
If a form vanishes on every processed vector, it has the same value
on P v as on v. Thus a separated vector is always retained.
-/
noncomputable section
namespace WLMI.Reduce.Elim
open Finset Function
variable {K : Type} [Field K] {d h : ℕ} {P : Tab K d d} {u v : Vector K d} {i j : Fin d}

abbrev Data (K : Type) (d h : ℕ) := Tab K d d × Lab d h

def act (P : Tab K d d) (v : Vector K d) : Vector K d :=
  fun i => ∑ j, P i j * v j

def kill (P : Tab K d d) (u : Vector K d) (i : Fin d) : Tab K d d :=
  fun j k => P j k - (u j / u i) * P i k

theorem kill_zero (hi : u i ≠ 0) (P : Tab K d d) (k : Fin d) :
    kill P u i i k = 0 := by simp [kill,div_self hi]

theorem kill_apply (P : Tab K d d) (u : Vector K d) (i : Fin d) (v : Vector K d) :
    act (kill P u i) v = act P v - (act P v i / u i) • u := by
  funext j
  simp only [act,kill,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
    div_eq_mul_inv]
  congr 1
  rw [sum_mul,sum_mul]
  exact sum_congr rfl fun k _ => by ring

def beginState (K : Type) [Field K] (d h : ℕ) : Data K d h :=
  (fun i j => if i = j then 1 else 0, vacant d h)

def Dead (z : Data K d h) : Prop :=
  ∀ j, z.2 j ≠ none → ∀ k, z.1 j k = 0

def live (z : Data K d h) (u : Vector K d) (i : Fin d) (a : Fin h) : Data K d h :=
  (kill z.1 u i,update z.2 i (some a))

variable {z : Data K d h}

theorem fresh (hz : Dead z) (hi : act z.1 v i ≠ 0) : z.2 i = none := by
  by_contra h
  exact hi (by simp [act,hz i h])

theorem dead_live (hz : Dead z) (hi : act z.1 v i ≠ 0) (a : Fin h) :
    Dead (live z (act z.1 v) i a) := by
  intro j hj k
  by_cases he : j = i
  · subst j; exact kill_zero hi _ _
  · have h : z.2 j ≠ none := by simpa [live,he] using hj
    have hh : act z.1 v j = 0 := by simp [act,hz j h]
    simp [live,kill,hh,hz j h]

variable [DecidableEq K]

def seek (v : Vector K d) : Option (Fin d) :=
  (scan fun i => if v i = 0 then none else some (0,i)).map Prod.snd

theorem seek_some (h : seek v = some i) : v i ≠ 0 := by
  unfold seek at h
  obtain ⟨y,hy,hi⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨j,hj⟩ := scan_mem hy
  split at hj
  · contradiction
  · cases hj; subst i; assumption

theorem seek_none (h : seek v = none) : v = 0 := by
  funext i
  by_contra hi
  obtain ⟨z,hz,_⟩ := scan_le (f := fun j => if v j = 0 then none else some (0,j))
    (i := i) (z := (0,i)) (by simp [show v i ≠ 0 from hi])
  simp [seek,hz] at h

def ingest (V : Fin h → Vector K d) (a : Fin h) (z : Data K d h) : Data K d h :=
  let u := act z.1 (V a)
  match seek u with
  | none => z
  | some i => live z u i a

def greedy (V : Fin h → Vector K d) : Lab d h :=
  ((List.finRange h).foldr (ingest V) (beginState K d h)).2

structure History (V : Fin h → Vector K d) (xs : List (Fin h)) (z : Data K d h) : Prop where
  dead : Dead z
  preserve : ∀ L : Form K d, (∀ a ∈ xs, L (V a) = 0) → ∀ v, L (act z.1 v) = L v
  retained : ∀ a ∈ xs, ∀ L : Form K d, L (V a) ≠ 0 →
    (∀ b, a < b → L (V b) = 0) → ∃ j, z.2 j = some a

theorem history (V : Fin h → Vector K d) (xs : List (Fin h)) (hs : xs.Pairwise (· < ·)) :
    History V xs (xs.foldr (ingest V) (beginState K d h)) := by
  induction xs with
  | nil =>
    refine ⟨by simp [Dead,beginState,vacant],?_,by simp⟩
    intro L _ v
    apply congrArg L
    funext i
    simp [act,beginState,ite_mul]
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.pairwise_cons.mp hs
    specialize ih hxs
    let z := xs.foldr (ingest V) (beginState K d h)
    change History V _ (ingest V a z)
    dsimp only [ingest]
    cases hq : seek (act z.1 (V a)) with
    | none =>
      refine ⟨ih.dead,fun L hL => ih.preserve L (fun b hb => hL _ (.tail _ hb)),?_⟩
      intro b hb L hL ht
      rcases List.mem_cons.mp hb with rfl|hb'
      · have he : L (act z.1 (V b)) = L (V b) := ih.preserve L (fun u hu => ht _ (ha u hu)) _
        rw [seek_none hq,map_zero] at he
        exact (hL he.symm).elim
      · exact ih.retained b hb' L hL ht
    | some i =>
      have hi := seek_some hq
      refine ⟨dead_live ih.dead hi a,?_,?_⟩
      · intro L hL v
        have he : ∀ u, L (act z.1 u) = L u :=
          ih.preserve L (fun b hb => hL _ (.tail _ hb))
        simp only [live,kill_apply,map_sub,map_smul,he,hL _ (.head _),smul_zero,sub_zero]
      · intro b hb L hL ht
        rcases List.mem_cons.mp hb with rfl|hb'
        · exact ⟨i,update_self ..⟩
        · obtain ⟨j,hj⟩ := ih.retained b hb' L hL ht
          have hn : j ≠ i := by
            rintro rfl
            rw [fresh ih.dead hi] at hj
            contradiction
          exact ⟨j,(update_of_ne hn ..).trans hj⟩

theorem captured (V : Fin h → Vector K d) (a : Fin h) (L : Form K d)
    (hn : L (V a) ≠ 0) (hz : ∀ b, a < b → L (V b) = 0) :
    ∃ j, greedy V j = some a :=
  (history V _ (List.pairwise_lt_finRange _)).retained _ (List.mem_finRange _) _ hn hz

end WLMI.Reduce.Elim
end

/-! # The streaming elimination cost: O((h+1)(d+1)²) -/
noncomputable section
namespace WLMI.Reduce.Elim
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {h d : ℕ}

def beginCode : Build K (fun _ : X => beginState K d h) (10+d*(10+d*20)) := by
  apply limit
  · apply pair
    · apply table; apply table
      apply Build.cond
      · scalar
      · exact atom .kone
      · exact atom .kzero
    · exact vacantCode
  · norm_num; ring_nf; omega

def actCode : Build K (fun p : Tab K d d × Vector K d => act p.1 p.2) (1+d*(6+d*60)) := by
  apply limit
  · apply table
    unfold act
    apply MM.sigma; scalar
  · ring_nf; omega

def seekCode : Build K (fun v : Vector K d => seek v) (30+d*160) := by
  apply limit
  · unfold seek
    apply mapO
    · apply scanCode; scalar
    · scalar
  · norm_num; ring_nf; omega

abbrev Hit (K : Type) (d h : ℕ) := ((Data K d h × Fin h) × Vector K d) × Fin d

def liveCode : Build K (fun x : Hit K d h => live x.1.1.1 x.1.2 x.2 x.1.1.2)
    (100+d*(70+d*200)) := by
  apply limit
  · unfold live
    apply pair
    · apply table; apply table
      unfold kill
      scalar
    · apply Build.replace <;> scalar
  · ring_nf; omega

abbrev Arg (K : Type) (d h : ℕ) := Data K d h × Fin h
def insert (z : Arg K d h) (u : Vector K d) :=
  match seek u with
  | none => z.1
  | Option.some i => live z.1 u i z.2

def insertCode : Build K (fun x : Arg K d h × Vector K d => insert x.1 x.2)
    (150+d*(230+d*200)) := by
  apply limit
  · refine' (casesO (K := K) (p := fun x : Arg K d h × Vector K d => seek x.2)
      (f := fun x => x.1.1) (g := fun x i => live x.1.1 x.2 i x.1.2)
      ((atom .snd).seq seekCode) _ liveCode).equal _
    rotate_left 1
    · scalar
    · intro x; unfold insert; cases seek x.2 <;> rfl
  · rw [max_eq_right (by omega)]
    ring_nf; omega

abbrev FoldArg (K : Type) (d h : ℕ) := (Fin h → Vector K d) × Fin h × Data K d h
def ingestCode : Build K (fun x : FoldArg K d h => ingest x.1 x.2.1 x.2.2)
    (500*(d+1)^2) := by
  apply limit
  · apply Build.seq (q := insertCode)
      (f := fun x : FoldArg K d h => ((x.2.2,x.2.1),act x.2.2.1 (x.1 x.2.1)))
    apply pair
    · scalar
    · apply Build.seq (q := actCode)
        (f := fun x : FoldArg K d h => (x.2.2.1,x.1 x.2.1)); scalar
  · ring_nf; omega

def greedyCode : Build K (fun V : Fin h → Vector K d => greedy V) (600*(h+1)*(d+1)^2) := by
  apply limit
  · exact (fold (g := fun V i z => ingest V i z) beginCode ingestCode).proj₂
  · ring_nf; omega

end WLMI.Reduce.Elim
end

/-!
# Blockwise randomized thinning

Each block is sorted, then partitioned into equally sized groups. In one
pass we retain at most r² whole groups in that block. All groups and all
blocks may share the same mask. Only the passes must be independent.
The union bound is over the global core, never over all n columns.
-/
noncomputable section
namespace WLMI.Reduce
open Finset LV
variable {K X : Type} [Field K] {r n b h m l : ℕ}

abbrev Grid (n b h m : ℕ) := Fin b → Fin h → Fin m → Fin n
abbrev Tape (l m : ℕ) := Fin l → Mask m

def Ranked (w : Wt n) (E : Grid n b h m) : Prop :=
  ∀ e, ∃ i j k, E i j k = e ∧
    ∀ j', j < j' → ∀ k', rankKey w e < rankKey w (E i j' k')

def flat (A : Fin b → Fin m → X) : Fin (b*m) → X :=
  fun u => A (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

@[simp] theorem flat_at (A : Fin b → Fin m → X) (i : Fin b) (j : Fin m) :
    flat A (finProdFinEquiv (i,j)) = A i j := by
  simp only [flat,Equiv.symm_apply_apply]

def retained (b l r m : ℕ) := b * (l * (r*r*m))

variable [DecidableEq K]
def groups (x : Input K r n) (A : Fin h → Fin m → Fin n) (w : Mask m) : Lab (r*r) h :=
  Elim.greedy fun i => aggregate x (A i) w

def collect (hh : 0 < h) (A : Fin h → Fin m → Fin n) (z : Lab (r*r) h) :
    Fin (r*r*m) → Fin n :=
  flat (fun d k => A ((z d).getD ⟨0,hh⟩) k)

def prune (hh : 0 < h) (x : Input K r n) (E : Grid n b h m) (w : Tape l m) :
    Fin (retained b l r m) → Fin n :=
  flat fun i => flat fun a => collect hh (E i) (groups x (E i) (w a))

variable {x : Input K r n} {E : Grid n b h m} {e : Fin n}

def Miss (hh : 0 < h) (x : Input K r n) (E : Grid n b h m) (w : Tape l m) (e : Fin n) :=
  ¬∃ v, prune hh x E w v = e

theorem captured {i : Fin b} {j : Fin h} {k : Fin m} {L : Form K (r*r)}
    (hh : 0 < h) (w : Tape l m) (he : E i j k = e)
    (hz : ∀ j', j < j' → ∀ k', L (tensor x (E i j' k')) = 0)
    (hm : Miss hh x E w e) (a : Fin l) :
    L (aggregate x (E i j) (w a)) = 0 := by
  by_contra hn
  obtain ⟨d,hd⟩ := Elim.captured (fun u => aggregate x (E i u) (w a)) j L hn
    (fun u hu => mask_ann x (E i u) L (hz u hu) _)
  change groups x (E i) (w a) d = some j at hd
  apply hm
  refine ⟨finProdFinEquiv (i,finProdFinEquiv (a,finProdFinEquiv (d,k))),?_⟩
  simp only [prune,collect,flat_at,hd,Option.getD_some,he]

theorem miss_bound (hh : 0 < h) (hr : Ranked x.2.2 E) (he : e ∈ core x) (l : ℕ) :
    2^l * mass (fun w : Tape l m => Miss hh x E w e) ≤ Fintype.card (Tape l m) := by
  obtain ⟨L,hn,hz⟩ := in_core.mp he
  obtain ⟨i,j,k,ha,hb⟩ := hr e
  have hz' := fun u hu t => hz _ (hb u hu t)
  have hne : L (tensor x (E i j k)) ≠ 0 := ha.symm ▸ hn
  have h₁ := mask_zero x (E i j) k L hne
  exact (Nat.mul_le_mul_left _ (mass_mono
    (fun w h => captured hh w ha hz' h))).trans (missed _ h₁ l)

theorem fails_bound (hh : 0 < h) (hr : Ranked x.2.2 E) (l : ℕ) :
    2^l * mass (fun w : Tape l m => certify (prune hh x E w) x = none) ≤
      r*r * Fintype.card (Tape l m) := by
  classical
  have hu : ∀ w : Tape l m, certify (prune hh x E w) x = none →
      ∃ e ∈ core x, Miss hh x E w e := by
    intro w hw
    by_contra! hne
    exact certify_ok (core_covers (fun e he => not_not.mp (hne e he))) hw
  have hp := union_bound _ (core x) (fun e w => Miss hh x E w e) hu
  apply (Nat.mul_le_mul_left _ hp).trans
  rw [Finset.mul_sum]
  exact (sum_le_sum (fun e he => miss_bound hh hr he l)).trans
    (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (core_size x))

theorem success_half (hh : 0 < h) (hr : Ranked x.2.2 E) (hl : 2*(r*r) ≤ 2^l) :
    2 * mass (fun w : Tape l m => certify (prune hh x E w) x = none) ≤
      Fintype.card (Tape l m) := by
  have hu := fails_bound hh hr l
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos (by decide) : 0 < 2^l)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 hu).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hl)

end WLMI.Reduce
end

/-! # Compiling blockwise thinning -/
noncomputable section
namespace WLMI.Reduce
open Model Model.Build MM
variable {K X Y : Type} [Field K] [DecidableEq K] {r n b h m l d a g : ℕ}

def flatCode : Build K (fun z : Fin b → Fin m → Y => flat z) (1+b*m*30) := by
  apply limit
  · apply table
    unfold flat
    apply Build.read
    · apply Build.read
      · scalar
      · apply highIndex; scalar
    · apply lowIndex; scalar
  · ring_nf; omega

def flatten {f : X → Fin b → Fin m → Y}
    (p : Build K (fun z : X × Fin b => f z.1 z.2) a) :
    Build K (fun x => flat (f x)) (1+b*(a+3)+(1+b*m*30)) :=
  (table (f := f) p).seq flatCode

abbrev Gather (n h m d : ℕ) := (Fin h → Fin m → Fin n) × Lab d h
def collectCode (hh : 0 < h) :
    Build K (fun z : Gather n h m (r*r) => collect hh z.1 z.2) (2+r*r*(4+m*100)) := by
  apply limit
  · unfold collect
    apply flatten; apply table
    scalar
    exact atom (.index ⟨0,hh⟩)
  · norm_num; ring_nf; omega

abbrev PassIn (K : Type) (r n h m : ℕ) := Input K r n × (Fin h → Fin m → Fin n) × Mask m
def groupsCode (F : Square) (hr : 0 < r) (hg : 0 < g) :
    Build K (fun z : PassIn K r n h (g*r) => groups z.1 z.2.1 z.2.2)
      (1+h*(30+aggPrice F*(g*r)*r*root r)+600*(h+1)*(r*r+1)^2) := by
  apply limit
  · apply Build.seq (q := Elim.greedyCode)
      (f := fun (z : PassIn K r n h (g*r)) i => aggregate z.1 (z.2.1 i) z.2.2)
    apply table
    apply Build.seq (q := aggregateCode F hr hg)
      (f := fun z : PassIn K r n h (g*r) × Fin h => (z.1.1,z.1.2.1 z.2,z.1.2.2))
    scalar
  · ring_nf; omega

def onePass (F : Square) (r h g : ℕ) :=
  30+h*(30+aggPrice F*(g*r)*r*root r)+600*(h+1)*(r*r+1)^2+r*r*(4+g*r*100)

def passCode (F : Square) (hr : 0 < r) (hg : 0 < g) (hh : 0 < h) :
    Build K (fun z : PassIn K r n h (g*r) =>
      collect hh z.2.1 (groups z.1 z.2.1 z.2.2)) (onePass F r h g) := by
  apply limit
  · exact (((atom .snd).proj₁).pair (groupsCode F hr hg)).seq (collectCode hh)
  · unfold onePass; omega

abbrev PruneIn (K : Type) (r n b h m l : ℕ) := Input K r n × Grid n b h m × Tape l m
def pruneTime (F : Square) (r b h g l : ℕ) :=
  2+b*(5+l*(50+onePass F r h g)+(l*(r*r*(g*r)))*30)+(b*(l*(r*r*(g*r))))*30

def pruneCode (F : Square) (hr : 0 < r) (hg : 0 < g) (hh : 0 < h) :
    Build K (fun z : PruneIn K r n b h (g*r) l => prune hh z.1 z.2.1 z.2.2)
      (pruneTime F r b h g l) := by
  apply limit
  · unfold prune
    apply flatten
    apply flatten
    apply Build.seq (q := passCode F hr hg hh)
      (f := fun z : (PruneIn K r n b h (g*r) l × Fin b) × Fin l =>
        (z.1.1.1,z.1.1.2.1 z.1.2,z.1.1.2.2 z.2)); scalar
  · unfold pruneTime
    ring_nf; omega

end WLMI.Reduce
end

/-! # Sorting polynomial-sized blocks, including partial blocks -/
noncomputable section
namespace WLMI.Reduce
open Model Model.Build Finset WLMI.Reduce.Sort
variable {K : Type} [Field K] [DecidableEq K] {n b h m a t : ℕ}

def interval (d : Fin n) (i : Fin b) (u : Fin m) : Fin n :=
  (MM.inside n (finProdFinEquiv (i,u)).val).getD d

def split (v : Fin (h*m) → Fin n) (j : Fin h) (k : Fin m) : Fin n :=
  v (finProdFinEquiv (j,k))

def layout (A : Routine K n (h*m) t) (d : Fin n) (b : ℕ) (w : Wt n) : Grid n b h m :=
  fun i => split (A.out w (interval d i))

theorem disjoint_order {j j' : Fin h} (hj : j < j') (k k' : Fin m) :
    finProdFinEquiv (j,k) < finProdFinEquiv (j',k') := by
  rw [Fin.lt_def,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  have he := Nat.mul_le_mul_left m (show j.val+1 ≤ j'.val from hj)
  rw [Nat.mul_succ] at he
  dsimp; omega

theorem split_rank {v : Fin (h*m) → Fin n} {w : Wt n} (hv : Sorted w v) (u : Fin (h*m)) :
    ∃ j k, split v j k = v u ∧
      ∀ j', j < j' → ∀ k', rankKey w (v u) < rankKey w (split v j' k') := by
  classical
  let C := univ.filter fun j => ∃ k, split v j k = v u
  have h : C.Nonempty :=
    ⟨(finProdFinEquiv.symm u).1,mem_filter.mpr ⟨mem_univ _,(finProdFinEquiv.symm u).2,
      by simp only [split,Prod.mk.eta,Equiv.apply_symm_apply]⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image C id h
  obtain ⟨k,hk⟩ := (mem_filter.mp hj).2
  refine ⟨j,k,hk,?_⟩
  intro j' hj' k'
  have hne : split v j' k' ≠ v u := fun he =>
    hj'.not_ge (hmax j' (mem_filter.mpr ⟨mem_univ _,_,he⟩))
  rw [← hk]
  exact lt_of_le_of_ne (sorted_le hv (disjoint_order hj' k k'))
    (fun he => hne ((rank_inj _ he.symm).trans hk))

theorem ranked_layout (A : Routine K n (h*m) t) (d : Fin n)
    (hn : n ≤ b*(h*m)) (w : Wt n) : Ranked w (layout A d b w) := by
  intro e
  let z := finProdFinEquiv.symm (Fin.castLE hn e)
  have he : interval d z.1 z.2 = e := by
    simp only [interval,z,Prod.mk.eta,Equiv.apply_symm_apply]
    simp [MM.inside]
  obtain ⟨u,hu⟩ := A.occurs w (interval d z.1) z.2
  have hx := split_rank (A.sorted w (interval d z.1)) u
  rw [hu,he] at hx
  exact ⟨z.1,hx⟩

def intervalCode (d : Fin n) : Build K (fun i : Fin b => (interval d i : Fin m → Fin n))
    (1+m*25) := by
  apply limit
  · apply table
    unfold interval
    apply getD
    · exact (MM.packIndex (atom .fst) (atom .snd)).seq (atom .val) |>.seq (atom (.inside n))
    · exact atom (.index d)
  · norm_num; ring_nf; omega

def splitCode : Build K (fun v : Fin (h*m) → Fin n => (split v : Fin h → Fin m → Fin n))
    (1+h*(4+m*25)) := by
  apply limit
  · apply table; apply table
    unfold split
    apply Build.read
    · scalar
    · apply MM.packIndex <;> scalar
  · ring_nf; omega

def layoutCode (A : Routine K n (h*m) t) (d : Fin n) (b : ℕ) :
    Build K (fun w => layout A d b w) (1+b*(15+t+h*(4+m*50))) := by
  apply limit
  · unfold layout
    apply table
    exact ((pair (atom .fst) ((atom .snd).seq (intervalCode d))).seq A.code).seq splitCode
  · ring_nf; omega

end WLMI.Reduce
end
