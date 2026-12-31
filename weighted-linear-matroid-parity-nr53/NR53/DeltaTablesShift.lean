import NR53.FlexSeries
import NR53.FlexFlags
import NR53.SparseKeysProgram

/-! Sums of scalar counts and indices for a class. The last statistic is used solely for a two-element class. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}
variable {I : Type*} {T : I → ℝ} {x : I → X}
  {n₁ m₁ r₁ t₁ w₁ : X → ℕ} {p₁ u₁ : X → Mem ℕ}
  {b₁ o₁ : X → Bool} {c₁ : X → Charts} {a₁ : X → Mem Bool}
open SparseKeys (Series Packet members Bounded)
variable {s₁ : X → Summary} {y₁ : X → Series} {Y : Series}

def massOf (n : ℕ) (p : Mem ℕ) (r : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ region p r n, f i

def census (n m : ℕ) (p : Mem ℕ) : Summary := fun r =>
  (massOf n p r (fun _ => 1),
    massOf n p r (fun i => if i < m then 1 else 0),
    massOf n p r (fun i => if i = r then 0 else i))

def register (n m : ℕ) (p u : Mem ℕ) : Charts :=
  ((p,u),census n m p,census n m u)

theorem census_counts :
    (census n m p r).1 = (tally m p n r).1 ∧
    (census n m p r).2.1 = (tally m p n r).2.1 := by
  simp only [census,massOf,cardinalities,← sum_filter]
  simp

theorem census_flags : flags n p (census n m p) = flags n p (tally m p n) := by
  simp only [flags,census_counts.1]

theorem census_switch :
    sendAt (register n m p u) o r = sendAt (tables n m p u) o r ∧
    freeAt (register n m p u) o r = freeAt (tables n m p u) o r := by
  simp only [sendAt,freeAt,keep,register,tables,census_counts]
  exact ⟨rfl,rfl⟩

theorem census_mate (c : Classes n p) (x : i < n) (a : Detach n m p u o i)
    (v : Classes n u) :
    otherAt (register n m p u) i = otherAt (tables n m p u) i := by
  have b : i ≠ 0 := fun e => v.origin_small (e ▸ a.2.2.1)
  obtain ⟨j,q,l,d,g⟩ := c.pair_set x b a.2.1
  rw [a.1] at l d g
  have h : region p i n = {i,j} := by
    simpa only [group,region,a.1] using g
  let r := otherAt (tables n m p u) i
  have z := witness (m:=m) q l d
  have t : r ∈ region p i n := mem_filter.mpr ⟨mem_range.mpr z.1,z.2.1⟩
  rw [h,mem_insert,mem_singleton] at t
  have y : r = j := t.resolve_left z.2.2
  change (∑ k ∈ region p i n, if k = i then 0 else k) = r
  rw [h,y,sum_insert (by simpa only [mem_singleton] using Ne.symm d)]
  simp [d]

theorem census_command (cr : Crossing n m p u) (x : i < n) :
    action F t b o (span m n b) (register n m p u) i = series F t b o n m p u i := by
  unfold series action
  rw [census_switch.1,census_switch.2]
  by_cases e : freeAt (tables n m p u) o i = true
  · rw [census_mate cr.fine x ((check_free cr.refines cr.size cr.coarse x).mp e) cr.coarse]
    rfl
  rw [ite_eq_right e,ite_eq_right e]
  rfl

/-! Two histogram writes suffice even when the old and new labels coincide. Both right sides read the pre-update histogram. -/
def shiftVal (a b r d x : ℕ) :=
  x + (if b = r then d else 0) - (if a = r then d else 0)

def shiftRow (m i a b : ℕ) (S : Summary) (r : ℕ) :=
  (shiftVal a b r 1 (S r).1,
   shiftVal a b r (if i < m then 1 else 0) (S r).2.1,
   shiftVal a b r (if i = r then 0 else i) (S r).2.2)

def shiftAt (m i a b : ℕ) (S : Summary) :=
  store (store S a (shiftRow m i a b S a)) b (shiftRow m i a b S b)

theorem shift_mass (f : ℕ → ℕ) (x : i < n) :
    shiftVal (p i) k r (f i) (massOf n p r f) = massOf n (store p i k) r f := by
  have y := mem_range.mpr x
  have g : (∑ j ∈ (range n).erase i, if p j = r then f j else 0) =
      ∑ j ∈ (range n).erase i, if store p i k j = r then f j else 0 := by
    refine sum_congr rfl fun j a => ?_
    rw [store_other _ _ (mem_erase.mp a).1]
  simp only [massOf,region,sum_filter,shiftVal]
  rw [← sum_erase_add _ (fun j => if p j = r then f j else 0) y,
    ← sum_erase_add _ (fun j => if store p i k j = r then f j else 0) y,
    g,store_same]
  omega

theorem shift_eval (S : Summary) :
    shiftAt m i j k S r = shiftRow m i j k S r := by
  unfold shiftAt
  by_cases a : r = k
  · rw [a,store_same]
  rw [store_other _ _ a]
  by_cases b : r = j
  · rw [b,store_same]
  simp only [store_other _ _ b,shiftRow,shiftVal,ite_eq_right (Ne.symm a),
    ite_eq_right (Ne.symm b),Nat.add_zero,Nat.sub_zero]

theorem shift_census (x : i < n) :
    shiftAt m i (p i) k (census n m p) = census n m (store p i k) := by
  funext r
  rw [shift_eval]
  exact Prod.ext (shift_mass (fun _ => 1) x)
    (Prod.ext (shift_mass (fun j => if j < m then 1 else 0) x)
      (shift_mass (fun j => if j = r then 0 else j) x))

/-! All three corrections expand to scalar reads, comparisons, addition and subtraction. -/
section
variable {i₁ j₁ k₁ d₁ x₁ : X → ℕ}

theorem fixed_shiftVal (a : Fixed F i₁) (b : Fixed F j₁) (r : Fixed F r₁)
    (d : Fixed F d₁) (s : Fixed F x₁) :
    Fixed F (fun x => shiftVal (i₁ x) (j₁ x) (r₁ x) (d₁ x) (x₁ x)) :=
  (s.inc (Fixed.by_test (b.eq r) d (.num 0))).dec (Fixed.by_test (a.eq r) d (.num 0))

theorem fixed_shiftRow (m : Fixed F m₁) (i : Fixed F i₁) (a : Fixed F j₁) (b : Fixed F k₁)
    (s : Fixed F s₁) (r : Fixed F r₁) :
    Fixed F (fun x => shiftRow (m₁ x) (i₁ x) (j₁ x) (k₁ x) (s₁ x) (r₁ x)) := by
  have g := s.get r
  exact (fixed_shiftVal a b r (.num 1) g.fst).pair
    ((fixed_shiftVal a b r (Fixed.by_test (i.lt m) (.num 1) (.num 0)) g.snd.fst).pair
      (fixed_shiftVal a b r (Fixed.by_test (i.eq r) (.num 0) i) g.snd.snd))

theorem fixed_shiftAt (m : Fixed F m₁) (i : Fixed F i₁) (a : Fixed F j₁) (b : Fixed F k₁)
    (s : Fixed F s₁) :
    Fixed F (fun x => shiftAt (m₁ x) (i₁ x) (j₁ x) (k₁ x) (s₁ x)) :=
  (s.put a (fixed_shiftRow m i a b s a)).put b (fixed_shiftRow m i a b s b)

end

/-! Initialization scans the label array once. This fee is separate from the sparse revisions. -/
def accrue (m k r : ℕ) (S : Summary) :=
  store S r (shiftRow m k (r+1) r S r)

theorem mass_next (f : ℕ → ℕ) :
    massOf (k+1) p r f = massOf k p r f + if p k = r then f k else 0 := by
  simp only [massOf,region,sum_filter,sum_range_succ]

theorem accrue_ok :
    accrue m k (p k) (census k m p) = census (k+1) m p := by
  funext r
  by_cases a : r = p k
  · subst r
    simp [accrue,store_same,shiftRow,shiftVal,census,mass_next]
  simp [accrue,store_other _ _ a,census,mass_next,Ne.symm a]

theorem census_init :
    scan (fun _ => (0,0,0)) (fun i s => accrue m i (p i) s) n = census n m p := by
  induction n with
  | zero => funext r; simp [scan,census,massOf,region]
  | succ n ih => rw [scan,ih,accrue_ok]

theorem paid_census (m : Fixed F m₁) (n : Fixed F n₁)
    (p : Fixed F (fun z : X × ℕ => p₁ z.1 z.2)) (x : I → X) (v : Budget T)
    (c : ∀ i, (n₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => census (n₁ (x i)) (m₁ (x i)) (p₁ (x i))) T := by
  have b := Fixed.var (F:=F) (X:=(X × ℕ) × Summary)
  have r := b.fst.seq p
  have f := b.snd.put r (fixed_shiftRow (b.fst.fst.seq m) b.fst.snd (r.inc (.num 1)) r b.snd r)
  have z := Fixed.num (X:=X) (F:=F) 0
  simp only [← census_init]
  exact n.payScan (z.pair (z.pair z)).empty f x v c

end NR53.Held.Online.Flex
