import WLMI.Distances.SketchPool
import WLMI.Delay.DelayVector

/-!
# Inner-product neighbors of minimum key

The tie break by slot number is used only within an incidence query.
A repeated physical point is allowed to occupy several slots.
-/
noncomputable section
namespace WLMI.Near
open Function Delay LV Sketch WLMI.Ordering
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}

abbrev Site (K : Type) (d : ℕ) := Key × Vec K d
abbrev Cloud (K : Type) (d m : ℕ) := Fin m → Site K d
abbrev Flags (m : ℕ) := Fin m → Bool

def openSet (m : ℕ) : Flags m := fun _ => true
def drop (v : Flags m) (i : Fin m) := update v i false

def rank (g : Cloud K d m) (i : Fin m) := toLex ((g i).1,i)
def nextTo (g : Cloud K d m) (v : Flags m) (x : Vec K d) (i : Fin m) :=
  v i = true ∧ x ⬝ᵥ (g i).2 ≠ 0

def nearest (g : Cloud K d m) (v : Flags m) (x : Vec K d) : Option (Fin m) := by
  classical
  let s := Finset.univ.filter (nextTo g v x)
  exact if he : s.Nonempty then some (s.exists_min_image (rank g) he).choose else none

variable {g : Cloud K d m} {v : Flags m} {x : Vec K d} {i j : Fin m}

theorem optimal (g : Cloud K d m) (v : Flags m) (x : Vec K d) :
    Sketch.Best (rank g) (nextTo g v x) (nearest g v x) := by
  classical
  dsimp only [nearest]
  split
  · rename_i he
    obtain ⟨ha,hb⟩ := (Finset.exists_min_image _ (rank g) he).choose_spec
    exact ⟨(Finset.mem_filter.mp ha).2,fun j hj =>
      hb j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)⟩
  · rename_i h
    exact fun i hi => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem found (hi : nearest g v x = some i) :
    nextTo g v x i ∧ ∀ j, nextTo g v x j → (g i).1 ≤ (g j).1 := by
  have he := optimal g v x
  rw [hi] at he
  exact ⟨he.1,fun j hj => (Prod.Lex.le_iff.mp (he.2 j hj)).elim le_of_lt (fun ht => ht.1.le)⟩

theorem missing (hi : nearest g v x = none) : ∀ j, ¬ nextTo g v x j := by
  have he := optimal g v x
  rw [hi] at he
  exact he

def form (x : Vec K d) : Vec K d →+ K where
  toFun y := x ⬝ᵥ y
  map_zero' := dotProduct_zero _
  map_add' := dotProduct_add _

def vectors (g : Cloud K d m) (v : Flags m) (i : Fin m) : Vec K d :=
  if v i then (g i).2 else 0

theorem vectors_drop (g : Cloud K d m) (v : Flags m) (i : Fin m) :
    vectors g (drop v i) = update (vectors g v) i 0 := by
  funext j
  by_cases he : j = i <;> simp [vectors,drop,he]

theorem incident (g : Cloud K d m) (v : Flags m) (x : Vec K d) (i : Fin m) :
    form x (vectors g v i) ≠ 0 ↔ nextTo g v x i := by
  cases hv : v i <;> simp [nextTo,vectors,hv,form]

omit [Field K] in
theorem rank_inj (g : Cloud K d m) : Injective (rank g) :=
  fun _ _ he => congrArg (fun e => (ofLex e).2) he

end WLMI.Near
end

/-! # A checked implementation of an ordered inner-product oracle -/
noncomputable section
namespace WLMI.Near
open Function Delay LV Sketch WLMI.Ordering
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
open Model Model.Build
variable [DecidableEq K]

def cmp : Comparator K (Cloud K d m) (Lex (Key × Fin m)) m where
  value := rank
  code := by
    apply Build.limit
    · apply equal (f := fun z : Cloud K d m × Fin m × Fin m =>
        if (z.1 z.2.1).1 ≤ (z.1 z.2.2).1 then
          if (z.1 z.2.2).1 ≤ (z.1 z.2.1).1 then decide (z.2.1 ≤ z.2.2) else true
        else false)
      · apply Build.cond
        · scalar
        · apply Build.cond
          · scalar
          · apply Reduce.Sort.cmpIndex <;> scalar
          · exact atom .yes
        · exact atom .no
      · rintro ⟨g,i,j⟩
        apply Bool.eq_iff_iff.mpr
        have hh : rank g i ≤ rank g j ↔ (g i).1 < (g j).1 ∨ (g i).1 = (g j).1 ∧ i ≤ j :=
          Prod.Lex.le_iff
        simp only [decide_eq_true_eq,hh]
        rcases lt_trichotomy (g i).1 (g j).1 with he|he|he
        · simp [he,he.le,he.not_ge]
        · simp [he]
        · simp [he.not_ge,he.ne',he.not_gt]
    · decide

def vectorCode : Build K (fun z : Cloud K d m × Flags m => vectors z.1 z.2)
    (1+m*(50+10*d)) := by
  apply Build.limit
  · apply table
    unfold vectors
    apply branch
    · scalar
    · scalar
    · apply table; exact atom .kzero
  · apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega

def plane : Interface K (Vec K d) (Vec K d) (1+d*40) (3+d*60) where
  L := form
  plus := vplus
  nil := by apply Build.limit; apply table; exact atom .kzero; omega
  test := dotCode

def unitFee (d h l : ℕ) := 20000*(d+1)*(h+1)*(l+1)

abbrev Reader (K : Type) [Field K] [DecidableEq K] (d m h l : ℕ) :=
  Forest (plane (K := K) (d := d)) m l (cost (1+d*40) l h*m)
    (cost (1+d*40) l h) (cost (3+d*60) l h)

structure Oracle (K : Type) [Field K] [DecidableEq K] (d m S h l : ℕ) where
  Data : Type
  encode : Bits S l → Cloud K d m → Flags m → Data
  erase : Data → Fin m → Data
  query : Data → Vec K d → Option (Fin m)
  set : ∀ w g v i, erase (encode w g v) i = encode w g (drop v i)
  exact : ∀ g v x, Likely (fun w => query (encode w g v) x = nearest g v x) (2*m)
  load : Build K (fun z : Bits S l × Cloud K d m × Flags m =>
    encode z.1 z.2.1 z.2.2) (m*unitFee d h l)
  remove : Build K (fun z : Data × Fin m => erase z.1 z.2) (unitFee d h l)
  ask : Build K (fun z : Data × Vec K d => query z.1 z.2) (unitFee d h l)

variable (A : Reader K d m h l) (hm : 0 < m) (hs : m ≤ S)

def store (w : Bits S l) (g : Cloud K d m) (v : Flags m) :=
  load A hs w (arrange (cmp (K := K)) hm g) (vectors g v)

theorem store_drop (w : Bits S l) (g : Cloud K d m) (v : Flags m) (i : Fin m) :
    erase A (store A hm hs w g v) i = store A hm hs w g (drop v i) := by
  unfold store; rw [vectors_drop,erase_eq _ _ _ (correct _ _ _)]

theorem store_exact (g : Cloud K d m) (v : Flags m) (x : Vec K d) :
    Likely (fun w : Bits S l =>
      pick A (store A hm hs w g v) x = nearest g v x) (2*m) := by
  have hp := correct (cmp (K := K)) hm g
  have ho := sorted (cmp (K := K)) hm g
  apply ((pick_ok A hs hp (key := rank g) ho (vectors g v) x).loosen (by omega)).map
  intro w hw
  apply Sketch.Best.unique (rank_inj g) _ (optimal g v x)
  have he : (fun i => form x (vectors g v i) ≠ 0) = nextTo g v x :=
    funext (fun i => propext (incident ..))
  rw [← he]; exact hw

abbrev LoadIn (K : Type) (d m S l : ℕ) := Bits S l × Cloud K d m × Flags m

def storeCode (hh : m ≤ 2^h) :
    Build K (fun z : LoadIn K d m S l => store A hm hs z.1 z.2.1 z.2.2)
      (m*unitFee d h l) := by
  apply Build.limit
  · unfold store
    apply Build.seq (q := loadCode A hs (hm.trans_le hs)) (f := fun z : LoadIn K d m S l =>
      (z.1,arrange (cmp (K := K)) hm z.2.1,vectors z.2.1 z.2.2))
    exact pair (atom .fst) (pair ((atom .snd).proj₁.seq (arrangeCode cmp hm))
      ((atom .snd).seq vectorCode))
  · have hy : levels m ≤ h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh
    have ht := Nat.mul_le_mul_right m hy
    unfold cost unitFee
    ring_nf at ht ⊢; omega

def oracle (hm : 0 < m) (hs : m ≤ S) (hh : m ≤ 2^h) : Oracle K d m S h l := by
  let H : Reader K d m h l := balanced plane l h hm hh
  refine ⟨Pool H,store H hm hs,erase H,pick H,store_drop H hm hs,store_exact H hm hs,
    storeCode H hm hs hh,(eraseCode H).limit ?_,(pickCode H).limit ?_⟩ <;>
    unfold cost unitFee <;> ring_nf <;> omega

end WLMI.Near
end
