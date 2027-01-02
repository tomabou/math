import NR15.Tier.Index

/-!
An interval of batched principal-kernel queries. Each occupied time
has one label, specified by its binary row mask. Gaps are allowed.
Across a subinterval of length k at most 2k coordinates may vary.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {F : Type} [Field F]

abbrev Raw (F : Type) := (ℕ × ℕ) × Grid F × Mem Bool × Grid Bool

structure Board (F : Type) where
  n : ℕ
  t : ℕ
  X : Grid F
  used : Mem Bool
  label : Grid Bool

def hit (n : ℕ) (p : ℕ → Bool) : Bool := NR53.scan false (fun i r => r || p i) n

theorem hit_iff (n : ℕ) (p : ℕ → Bool) : hit n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [hit,NR53.scan]
  | succ n h =>
    change (hit n p || p n) = true ↔ _
    rw [Bool.or_eq_true,h]
    constructor
    · rintro (⟨i,l,e⟩|e)
      · exact ⟨i,Nat.lt_succ_of_lt l,e⟩
      · exact ⟨n,Nat.lt_succ_self _,e⟩
    · rintro ⟨i,l,e⟩
      by_cases a : i = n
      · exact Or.inr (a ▸ e)
      · exact Or.inl ⟨i,by omega,e⟩

def someBit (t : ℕ) (u : Mem Bool) (v : Grid Bool) (b : Bool) (i : ℕ) :=
  hit t (fun j => u j && decide (v j i = b))

def someMask (n t : ℕ) (u : Mem Bool) (v : Grid Bool) (b : Bool) :=
  tab false n (someBit t u v b)

def everyMask (n : ℕ) (present missing : Mem Bool) :=
  tab false n (fun i => present i && !missing i)

namespace Board
variable (x : Board F)

def raw : Raw F := ((x.n,x.t),x.X,x.used,x.label)

def A := block x.n x.n x.X

def set (i : ℕ) := ids x.n (x.label i)

def Asks (i : ℕ) := i < x.t ∧ x.used i = true

def Active (l k i : ℕ) := l ≤ i ∧ i < l+k ∧ x.used i = true

def mixed (l k : ℕ) : Finset (Fin x.n) := by
  classical
  exact univ.filter (fun r => ∃ i j, x.Active l k i ∧ x.Active l k j ∧
    x.label i r.val ≠ x.label j r.val)

omit [Field F] in
theorem mixed_iff (l k : ℕ) (r : Fin x.n) : r ∈ x.mixed l k ↔
    ∃ i j, x.Active l k i ∧ x.Active l k j ∧ x.label i r.val ≠ x.label j r.val := by
  classical
  simp [mixed]

def present := someMask x.n x.t x.used x.label true

def missing := someMask x.n x.t x.used x.label false

def fixed := everyMask x.n x.present x.missing

def union := ids x.n x.present

def core := ids x.n x.fixed

omit [Field F] in
theorem some_iff (b : Bool) (r : Fin x.n) :
    someMask x.n x.t x.used x.label b r.val = true ↔
      ∃ i, x.Asks i ∧ x.label i r.val = b := by
  simp [someMask,someBit,hit_iff,Asks,and_assoc]

omit [Field F] in
theorem union_iff (r : Fin x.n) : r ∈ x.union ↔ ∃ i, x.Asks i ∧ r ∈ x.set i := by
  simp [union,present,some_iff,set]

omit [Field F] in
theorem core_iff (r : Fin x.n) : r ∈ x.core ↔
    r ∈ x.union ∧ ∀ i, x.Asks i → r ∈ x.set i := by
  simp [core,fixed,everyMask,union,missing,set,Bool.eq_false_iff,-Bool.not_eq_true,some_iff]

omit [Field F] in
theorem set_subset {i : ℕ} (h : x.Asks i) : x.set i ⊆ x.union :=
  fun r m => (x.union_iff r).mpr ⟨i,h,m⟩

omit [Field F] in
theorem core_subset {i : ℕ} (h : x.Asks i) : x.core ⊆ x.set i :=
  fun r m => ((x.core_iff r).mp m).2 i h

omit [Field F] in
theorem varying : x.union \ x.core ⊆ x.mixed 0 x.t := by
  intro r h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨i,a,e⟩ := (x.union_iff r).mp u
  rw [core_iff] at v
  push Not at v
  obtain ⟨j,b,d⟩ := v u
  refine (x.mixed_iff _ _ _).mpr ⟨i,j,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,by simpa using a.1,a.2⟩
  · exact ⟨Nat.zero_le _,by simpa using b.1,b.2⟩
  · exact fun eq => d ((mem_ids _ _).mpr (eq ▸ ((mem_ids _ _).mp e)))

structure Valid : Prop where
  pos : 0 < x.n
  size : x.n ≤ 8*x.t + 2
  alt : Alt x.A
  query : ∀ i, x.Asks i → Query x.A (x.set i)
  variation : ∀ l k, l+k ≤ x.t → (x.mixed l k).card ≤ 2*k

def Correct (Y : Grid F) :=
  ∀ i, x.Asks i → Line F (padded x.A (x.set i)) (fun r => Y r.val i)

end Board
end NR15.Tier.Stream
