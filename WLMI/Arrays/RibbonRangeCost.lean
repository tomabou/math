import WLMI.Arrays.SumTree

/-!
# A vector of scalar sum trees

One target can be cleared in all coordinates. An entire coordinate
can also be replaced without rebuilding the trees of its neighbors.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Ribbon
open Function LV WLMI.Ordering Delay
variable {K : Type} [Field K] [DecidableEq K] {n h d l f : ℕ}

abbrev Forest (K : Type) [Field K] [DecidableEq K] (n h : ℕ) :=
  SumTree.Store K n (200*(h+1)*n) (200*(h+1))
variable (T : Forest K n h)
abbrev Strip (l : ℕ) := Fin l → T.Data
abbrev Index (d l : ℕ) := Fin d → Strip T l

def strand (w : Bits n l) (p : Perm n) (v : Vec K n) : Strip T l :=
  fun t => T.load (fun i => if w t i then v (p.1 i) else 0)

def load (w : Bits n l) (p : Perm n) (M : Tab K d n) : Index T d l :=
  fun j => strand T w p (M j)

def cut (M : Tab K d n) (i : Fin n) : Tab K d n := fun j => update (M j) i 0
def erase (p : Perm n) (X : Index T d l) (i : Fin n) : Index T d l :=
  fun j t => T.set (X j t) (p.2 i) 0

def plant (w : Bits n l) (p : Perm n) (X : Index T d l) (j : Fin d) (v : Vec K n) :=
  update X j (strand T w p v)

theorem plant_ok (w : Bits n l) (p : Perm n) (M : Tab K d n) (j : Fin d) (v : Vec K n) :
    plant T w p (load T w p M) j v = load T w p (update M j v) := by
  funext i; by_cases hi : i = j <;> simp [hi,plant,load]

theorem erase_ok (w : Bits n l) {p : Perm n} (hp : Ordering.Correct p)
    (M : Tab K d n) (i : Fin n) :
    erase T p (load T w p M) i = load T w p (cut M i) := by
  funext j t
  simp only [erase,load,strand,T.write,cut]
  congr 1
  funext x
  by_cases hx : x = p.2 i
  · simp [hx,hp.atIndex]
  · have hi : p.1 x ≠ i := fun h => hx ((hp.pos x).symm.trans (congrArg p.2 h))
    simp [hx,hi]

def digest (X : Index T d l) (q : Vec K d) (i : Fin n) (t : Fin l) :=
  ∑ j, q j * T.get (X j t) i

def value (M : Tab K d n) (q : Vec K d) (i : Fin n) := ∑ j, q j * M j i

def window (v : Vec K n) (p : Perm n) (i j : Fin n) : K :=
  if j ≤ i then v (p.1 j) else 0

theorem digest_ok (w : Bits n l) (p : Perm n) (M : Tab K d n) (q : Vec K d) (i : Fin n) :
    digest T (load T w p M) q i =
      Sketch.summed (Sketch.mask (window (value M q) p i) id w) := by
  funext t
  simp only [digest,load,strand,T.read,SumTree.partialSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Sketch.summed; rw [Finset.sum_apply]
  apply Finset.sum_congr rfl; intro j _
  by_cases hi : j ≤ i <;> cases hx : w t j <;> simp [Sketch.mask,window,hi,hx,value]

def quiet (X : Index T d l) (q : Vec K d) (i : Fin n) :=
  !(Sketch.detects (AddMonoidHom.id K) (digest T X q i))

theorem accurate (p : Perm n) (M : Tab K d n) (q : Vec K d) :
    Likely (fun w : Bits n l => ∀ i, quiet T (load T w p M) q i = true ↔
      ∀ j, j ≤ i → value M q (p.1 j) = 0) n := by
  have h := Likely.all (fun i => Sketch.detection (l := l) (AddMonoidHom.id K)
    (window (value M q) p i) id injective_id)
  rw [Fintype.card_fin,mul_one] at h
  apply h.map
  intro w hw i
  simp only [quiet,digest_ok,Bool.not_eq_true',← Bool.not_eq_true,hw]
  simp [window]

def seek (X : Index T d l) (q : Vec K d) : Option (Fin n) :=
  MM.inside n (Bisect.lower (quiet T X q) h)

theorem expected {P : Fin n → Prop} {f : Fin n → Bool}
    (hf : ∀ i, f i = true ↔ ∀ j, j ≤ i → ¬P j) (hn : n ≤ 2^h) :
    Sketch.First P (MM.inside n (Bisect.lower f h)) := by
  classical
  by_cases he : ∃ i, P i
  · obtain ⟨i,hi,hu⟩ := (Finset.univ.filter P).exists_min_image id
      (by simpa [Finset.Nonempty] using he)
    have hi' : P i := (Finset.mem_filter.mp hi).2
    have hm : ∀ j, P j → i ≤ j := fun j hj => hu j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have ho (j : Fin n) : f j = true ↔ j.val < i.val := by
      rw [hf]
      exact ⟨fun hg => lt_of_not_ge fun h => hg i h hi',
        fun h k hk hp => not_lt_of_ge ((hm k hp).trans hk) h⟩
    rw [Bisect.lower_ok i.isLt.le ho hn,MM.inside,dite_eq_left i.isLt]
    exact ⟨hi',hm⟩
  · push Not at he
    have ho (j : Fin n) : f j = true ↔ j.val < n :=
      ⟨fun _ => j.isLt,fun _ => (hf j).mpr fun k _ => he k⟩
    rw [Bisect.lower_ok le_rfl ho hn,MM.inside,dite_eq_right (lt_irrefl n)]
    exact he

def pick (p : Perm n) (X : Index T d l) (q : Vec K d) :=
  (seek T X q).map p.1

theorem pick_ok (hn : n ≤ 2^h) {p : Perm n} (hp : Ordering.Correct p)
    (M : Tab K d n) (q : Vec K d) :
    Likely (fun w : Bits n l =>
      Sketch.Best p.2 (fun j => value M q j ≠ 0) (pick T p (load T w p M) q)) n := by
  apply (accurate T p M q).map
  intro w hw
  apply Sketch.First.best hp (by simp only [hp.pos]; exact monotone_id)
  apply expected _ hn
  simpa using hw

end WLMI.Ribbon
end

/-! # Work of a partial sum query, first hit and coordinate replacement -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Ribbon
open Function LV WLMI.Ordering Delay
variable {K : Type} [Field K] [DecidableEq K] {n h d l f : ℕ}

open Model Model.Build
variable (T : Forest K n h)
def strandFee (n h l : ℕ) := 400*(h+1)*(n+1)*(l+1)
def strandCode : Build K (fun z : Bits n l × Perm n × Vec K n =>
    strand T z.1 z.2.1 z.2.2) (strandFee n h l) := by
  apply Build.limit
  · unfold strand
    apply table
    apply Build.seq (q := T.make)
      (f := fun z : (Bits n l × Perm n × Vec K n) × Fin l =>
        fun i => if z.1.1 z.2 i then z.1.2.2 (z.1.2.1.1 i) else 0)
    apply table
    apply branch
    · scalar
    · scalar
    · exact atom .kzero
  · unfold strandFee; norm_num; ring_nf; omega

def loadFee (n d h l : ℕ) := 500*(n+1)*(d+1)*(h+1)*(l+1)
def loadCode : Build K (fun z : Bits n l × Perm n × Tab K d n =>
    load T z.1 z.2.1 z.2.2) (loadFee n d h l) := by
  apply Build.limit
  · unfold load
    apply table
    exact (pair (atom .fst).proj₁
      (pair (atom .fst).proj₂.proj₁ (Build.read (atom .fst).proj₂.proj₂ (atom .snd)))).seq
        (strandCode T)
  · unfold loadFee strandFee; ring_nf; omega

def eraseFee (d h l : ℕ) := 500*(d+1)*(h+1)*(l+1)
def eraseCode : Build K (fun z : Perm n × Index T d l × Fin n =>
    erase T z.1 z.2.1 z.2.2) (eraseFee d h l) := by
  apply Build.limit
  · unfold erase
    apply table; apply table
    exact (pair (Build.read (Build.read (atom .fst).proj₁.proj₂.proj₁ (atom .fst).proj₂)
        (atom .snd))
      (pair (Build.read (atom .fst).proj₁.proj₁.proj₂ (atom .fst).proj₁.proj₂.proj₂)
        (atom .kzero))).seq T.change
  · unfold eraseFee; ring_nf; omega

def plantFee (n d h l : ℕ) := 500*(n+d+1)*(h+1)*(l+1)
abbrev PlantIn (d l : ℕ) := Bits n l × Perm n × Index T d l × Fin d × Vec K n
def plantCode : Build K (fun z : PlantIn T d l =>
    plant T z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (plantFee n d h l) := by
  apply Build.limit
  · unfold plant
    apply replace
    · scalar
    · scalar
    · exact (pair (atom .fst) (pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂.proj₂)).seq
        (strandCode T)
  · unfold plantFee strandFee; ring_nf; omega

abbrev Ask (d l : ℕ) := Index T d l × Vec K d
def sumCode : Build K (fun z : Ask T d l × Fin n × Fin l =>
    digest T z.1.1 z.1.2 z.2.1 z.2.2) (100+400*(d+1)*(h+1)) := by
  apply Build.limit
  · unfold digest
    apply MM.sigma
    apply kmul
    · scalar
    · exact (pair (Build.read (Build.read (atom .fst).proj₁.proj₁ (atom .snd))
        (atom .fst).proj₂.proj₂) (atom .fst).proj₂.proj₁).seq T.peek
  · ring_nf; omega

def testFee (d h l : ℕ) := 1000*(d+1)*(h+1)*(l+1)
def testCode : Build K (fun z : Ask T d l × Fin n => quiet T z.1.1 z.1.2 z.2)
    (testFee d h l) := by
  apply Build.limit
  · unfold quiet Sketch.detects
    apply bn
    apply Build.fold (g := fun (z : Ask T d l × Fin n) i b =>
        if digest T z.1.1 z.1.2 z.2 i = 0 then b else true)
    · exact atom .no
    · apply Build.cond
      · exact ((pair (atom .fst).proj₁
          (pair (atom .fst).proj₂ (atom .snd).proj₁)).seq (sumCode T)).isZero
      · scalar
      · exact atom .yes
  · unfold testFee; norm_num; ring_nf; omega

def pickFee (d h l : ℕ) := 2000*(d+1)*(h+1)^2*(l+1)
def pickCode : Build K (fun z : Perm n × Ask T d l =>
    pick T z.1 z.2.1 z.2.2) (pickFee d h l) := by
  apply Build.limit
  · unfold pick
    apply mapO (g := fun z : Perm n × Ask T d l => z.1.1)
    · exact ((atom .snd).seq (Bisect.code (F := fun z : Ask T d l => quiet T z.1 z.2)
        (testCode T) h)).seq (atom (.inside n))
    · scalar
  · unfold pickFee testFee; norm_num; ring_nf; omega

end WLMI.Ribbon
end

/-! # A first nonzero dot product in a specified half-open interval -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Ribbon
open Function LV WLMI.Ordering Delay
variable {K : Type} [Field K] [DecidableEq K] {n h d l a b : ℕ}
variable (T : Forest K n h)

def pref (X : Index T d l) (q : Vec K d) (a : ℕ) (t : Fin l) : K :=
  if a = 0 then 0 else ((MM.inside n (a-1)).map (fun i => digest T X q i t)).getD 0

def part (v : Vec K n) (p : Perm n) (a : ℕ) (i : Fin n) :=
  if i.val < a then v (p.1 i) else 0

theorem pref_ok (w : Bits n l) (p : Perm n) (M : Tab K d n) (q : Vec K d) (ha : a ≤ n) :
    pref T (load T w p M) q a = Sketch.summed (Sketch.mask (part (value M q) p a) id w) := by
  cases a with
  | zero =>
    funext t; simp [pref,part,Sketch.summed,Finset.sum_apply,Sketch.mask]
  | succ a =>
    have h : a < n := ha
    have e : part (value M q) p (a+1) = window (value M q) p ⟨a,h⟩ := by
      funext i
      simp [part,window,Fin.le_def]
    funext t
    simp [pref,e,MM.inside,h,digest_ok]

def cap (a b : ℕ) := if a ≤ b then a else b

def diff (X : Index T d l) (q : Vec K d) (a b : ℕ) (i : Fin n) (t : Fin l) : K :=
  pref T X q (cap (i.val+1) b) t - pref T X q (cap a (cap (i.val+1) b)) t

def piece (v : Vec K n) (p : Perm n) (a b : ℕ) (i j : Fin n) :=
  if j ≤ i ∧ a ≤ j.val ∧ j.val < b then v (p.1 j) else 0

theorem cap_le (a b : ℕ) : cap a b ≤ b := by unfold cap; split <;> omega

theorem diff_ok (w : Bits n l) (p : Perm n) (M : Tab K d n) (q : Vec K d) (a : ℕ)
    (hb : b ≤ n) (i : Fin n) :
    diff T (load T w p M) q a b i =
      Sketch.summed (Sketch.mask (piece (value M q) p a b i) id w) := by
  have hc := (cap_le (i.val+1) b).trans hb
  funext t
  rw [diff,pref_ok T _ _ _ _ hc,pref_ok T _ _ _ _ ((cap_le a _).trans hc)]
  simp only [Sketch.summed,Finset.sum_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : w t j
  · simp only [Sketch.mask,id_eq,h,ite_true,part,piece,cap]
    split_ifs <;> first | omega | simp
  · simp [Sketch.mask,h]

def blank (X : Index T d l) (q : Vec K d) (a b : ℕ) (i : Fin n) :=
  !(Sketch.detects (AddMonoidHom.id K) (diff T X q a b i))

def findIn (p : Perm n) (X : Index T d l) (q : Vec K d) (a b : ℕ) :=
  (MM.inside n (Bisect.lower (blank T X q a b) h)).map p.1

def InRange (p : Perm n) (v : Vec K n) (a b : ℕ) (i : Fin n) :=
  a ≤ (p.2 i).val ∧ (p.2 i).val < b ∧ v i ≠ 0

theorem findIn_ok (hn : n ≤ 2^h) {p : Perm n} (hp : Ordering.Correct p)
    (M : Tab K d n) (q : Vec K d) (a : ℕ) (hb : b ≤ n) :
    Likely (fun w : Bits n l =>
      Sketch.Best p.2 (InRange p (value M q) a b) (findIn T p (load T w p M) q a b)) n := by
  have g := Likely.all (fun i => Sketch.detection (l:=l) (AddMonoidHom.id K)
    (piece (value M q) p a b i) id injective_id)
  rw [Fintype.card_fin,mul_one] at g
  apply g.map
  intro w hw
  apply Sketch.First.best hp (by simp only [hp.pos]; exact monotone_id)
  apply expected _ hn
  intro i
  simp only [blank,diff_ok T w p M q a hb,Bool.not_eq_true',← Bool.not_eq_true,hw,
    AddMonoidHom.id_apply,not_exists,not_not,InRange,hp.pos]
  constructor
  · intro z j hj r
    have := z j
    rw [piece,ite_eq_left ⟨hj,r.1,r.2.1⟩] at this
    exact r.2.2 this
  · intro z j
    unfold piece
    split
    · next g => exact not_ne_iff.mp fun r => z j g.1 ⟨g.2.1,g.2.2,r⟩
    · rfl

end WLMI.Ribbon
end

/-! # Cost of interval search by two prefix sums -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Ribbon
open Function LV WLMI.Ordering Delay
variable {K : Type} [Field K] [DecidableEq K] {n h d l a b : ℕ}
variable (T : Forest K n h)

open Model Model.Build
variable {X : Type} {c : ℕ}

abbrev SumIn (d l : ℕ) := Ask T d l × ℕ × Fin l

def prefCode : Build K (fun z : SumIn T d l =>
    pref T z.1.1 z.1.2 z.2.1 z.2.2) (1000*(d+1)*(h+1)) := by
  apply Build.limit
  · unfold pref
    apply Build.cond
    · scalar
    · exact atom .kzero
    · apply getD
      · apply mapO (g:=fun (z : SumIn T d l) (i : Fin n) => digest T z.1.1 z.1.2 i z.2.2)
        · exact ((pair (atom .snd).proj₁ (atom .oneNat)).seq (atom .nsub)).seq (atom (.inside n))
        · exact (pair (atom .fst).proj₁ (pair (atom .snd) (atom .fst).proj₂.proj₂)).seq (sumCode T)
      · exact atom .kzero
  · apply le_trans (b:=500+400*(d+1)*(h+1)) (by omega); ring_nf; omega

def capC {f g : X → ℕ} (u : Build K f a) (v : Build K g b) :
    Build K (fun z => cap (f z) (g z)) (a+b+1+2+1+max a b) :=
  Build.cond (natLE u v) u v

def prefC {f : X → Ask T d l} {g : X → ℕ} {i : X → Fin l}
    (u : Build K f a) (v : Build K g b) (q : Build K i c) :
    Build K (fun z => pref T (f z).1 (f z).2 (g z) (i z)) (a+(b+c+1)+1+1000*(d+1)*(h+1)) :=
  (u.pair (v.pair q)).seq (prefCode T)

abbrev RangeIn (d l : ℕ) := Ask T d l × ℕ × ℕ

def diffCode : Build K (fun z : RangeIn T d l × Fin n × Fin l =>
    diff T z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2.1 z.2.2) (3000*(d+1)*(h+1)) := by
  let f : Build K (fun z : RangeIn T d l × Fin n × Fin l =>
      cap (z.2.1.val+1) z.1.2.2) 100 :=
    (capC (nadd ((atom .snd).proj₁.seq (atom .val)) (atom .oneNat))
      (atom .fst).proj₂.proj₂).limit (by decide)
  apply Build.limit
  · exact ksub (prefC T (atom .fst).proj₁ f (atom .snd).proj₂)
      (prefC T (atom .fst).proj₁ (capC (atom .fst).proj₂.proj₁ f) (atom .snd).proj₂)
  · norm_num; ring_nf; omega

def blankCode : Build K (fun z : RangeIn T d l × Fin n =>
    blank T z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) (4000*(d+1)*(h+1)*(l+1)) := by
  apply Build.limit
  · unfold blank Sketch.detects
    apply bn
    apply Build.fold (g := fun (z : RangeIn T d l × Fin n) i b =>
        if diff T z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2 i = 0 then b else true)
    · exact atom .no
    · apply Build.cond
      · exact ((pair (atom .fst).proj₁
          (pair (atom .fst).proj₂ (atom .snd).proj₁)).seq (diffCode T)).isZero
      · scalar
      · exact atom .yes
  · norm_num; ring_nf; omega

def rangeFee (d h l : ℕ) := 5000*(d+1)*(h+1)^2*(l+1)
def rangeCode : Build K (fun z : Perm n × RangeIn T d l =>
    findIn T z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2) (rangeFee d h l) := by
  apply Build.limit
  · unfold findIn
    apply mapO (g := fun z : Perm n × RangeIn T d l => z.1.1)
    · exact ((atom .snd).seq (Bisect.code
        (F := fun z : RangeIn T d l => blank T z.1.1 z.1.2 z.2.1 z.2.2)
        (blankCode T) h)).seq (atom (.inside n))
    · scalar
  · unfold rangeFee; norm_num; ring_nf; omega

end WLMI.Ribbon
end
