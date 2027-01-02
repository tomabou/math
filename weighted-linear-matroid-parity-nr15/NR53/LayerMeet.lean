import NR53.UndoPaid

/-! Detect a common ancestor from the round snapshots, including cuts
whose own weight is zero because they were already enlarged in the same round. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse.Heads
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}

section

def together (f : File F) (x y k : ℕ) :=
  !(decide (belongs f k x = 0)) && decide (belongs f k x = belongs f k y)

def meet (f : File F) (x y : ℕ) :=
  leastTime f.1.1 f.1.1 (fun k => if together f x y k then k else f.1.1)

structure Times (t : UMP.HI.State (Node p r N) F) (a : ℕ) (f : File F) : Prop where
  height : f.1.1 = a
  mono : ∀ H ∈ t.cuts, ∀ K ∈ t.cuts, H ⊆ K → t.tick H ≤ t.tick K
  bound : ∀ H ∈ t.cuts, t.tick H ≤ a
  iff : ∀ x y : Node p r N, ∀ k < a,
    together f (ident x) (ident y) k = true ↔
      ∃ H ∈ t.cuts, x ∈ H ∧ y ∈ H ∧ t.tick H ≤ k

omit [DecidableEq F] [Field F] in
theorem enclose (h : H ∈ t.cuts) : ∃ K, Top t K ∧ H ⊆ K := by
  let T := t.cuts.filter (fun K => H ⊆ K)
  have e : H ∈ T := mem_filter.mpr ⟨h,Subset.rfl⟩
  obtain ⟨K,m,b⟩ := exists_max_image T card ⟨H,e⟩
  obtain ⟨v,u⟩ := mem_filter.mp m
  refine ⟨K,⟨v,fun L w sub => ?_⟩,u⟩
  exact (eq_of_subset_of_card_le sub (b _ (mem_filter.mpr ⟨w,u.trans sub⟩))).ge

theorem times (c : Simulation F) (h : Tall z d) :
    Times (frameAt z (d/2+1)) (d/2) (file c z d) := by
  have v := extracted c h
  have u := v.series.time _ le_rfl
  refine ⟨rfl,u.mono,u.bound,?_⟩
  intro x y k w
  have g := v.groups _ w
  have je (H) (i) (m : H = part (pos z.1.pairs z.1.rows (reserve z)) (extract c z d (k+1)) i)
      (x) : x ∈ H ↔ belongs (file c z d) k (ident x) = i+1 := by
    rw [m];exact in_part
  simp only [together,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  constructor
  · rintro ⟨l,e⟩
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero l
    let H := part (pos z.1.pairs z.1.rows (reserve z)) (extract c z d (k+1)) i
    have m : x ∈ H := (je H i rfl x).mpr hi
    have n : y ∈ H := (je H i rfl y).mpr (e.symm.trans hi)
    obtain ⟨p,t⟩ := (v.series.seen (by omega : k+1 ≤ d/2+1)).mp
      ((g H).mpr ⟨⟨x,m⟩,i,rfl⟩).1
    exact ⟨H,p,m,n,Nat.le_of_lt_succ t⟩
  · rintro ⟨H,m,l,r,t⟩
    obtain ⟨K,p,sub⟩ := enclose ((v.series.seen (by omega : k+1 ≤ d/2+1)).mpr
      ⟨m,Nat.lt_succ_of_le t⟩)
    obtain ⟨_,i,q⟩ := (g K).mp p
    have a := (je _ _ q x).mp (sub l)
    exact ⟨a.symm ▸ Nat.succ_ne_zero _,a.trans ((je _ _ q y).mp (sub r)).symm⟩

end

/-! The first common round is sufficient, even if several ancestors
were born at once. The cutoff doubles as the root timestamp. -/
namespace Times
variable (w : Times t a f)

include w

omit [Field F] [DecidableEq F] in
theorem lower :
    k ≤ meet f (ident x) (ident y) ↔ k ≤ a ∧
      ∀ H ∈ t.cuts, x ∈ H → y ∈ H → k ≤ t.tick H := by
  rw [meet,least_iff,w.height]
  constructor
  · rintro ⟨h,u⟩
    refine ⟨h,fun H m r s => ?_⟩
    by_cases l : t.tick H < a
    · have e := u _ l
      rw [ite_eq_left ((w.iff x y _ l).mpr ⟨H,m,r,s,le_rfl⟩)] at e
      exact e
    · omega
  · rintro ⟨h,u⟩
    refine ⟨h,fun j l => ?_⟩
    split
    · next e =>
      obtain ⟨H,m,r,s,b⟩ := (w.iff x y j l).mp e
      exact (u H m r s).trans b
    · exact h

omit [Field F] [DecidableEq F] in
theorem stamp {b : ℤ}
    (s : ((cfg J S N).frozen t a).StampedAt ((cfg J S N).view t).time x y b) :
    b = 2*(meet f (ident x) (ident y):ℤ)+1 := by
  have h := (w.lower (x := x) (y := y)).mp le_rfl
  cases s with
  | root g =>
    have e := (w.lower (x := x) (y := y)).mpr ⟨le_rfl,fun K m l r => (g K m ⟨l,r⟩).elim⟩
    rw [le_antisymm h.1 e];rfl
  | inner H m =>
    obtain ⟨p,l,r,u⟩ := m
    have e := (w.lower (x := x) (y := y)).mpr
      ⟨w.bound _ p, fun K v g b => w.mono H p _ v (u K v g b)⟩
    rw [le_antisymm (h.2 _ p l r) e];rfl

end Times

/-! A scalar check for the earliest common round. The two adjacent
membership tests replace a traversal of all cuts per matrix entry. -/
section
variable {X : Type} {I : Type*} {U : I → ℝ}

def byThen (f : File F) (x y k : ℕ) :=
  !(decide (k < f.1.1)) || together f x y k

def exactly (f : File F) (x y k : ℕ) :=
  byThen f x y k && (decide (k = 0) || !byThen f x y (k-1))

def equalPrice (f : File F) (x y : ℕ) (s : ℤ) :=
  let k := s.toNat / 2
  decide (s = 2*(k:ℤ)+1) && exactly f x y k

namespace Times
variable (w : Times t a f)
include w

omit [DecidableEq F] [Field F] in
theorem then_iff (x y : Node p r N) (k : ℕ) :
    byThen f (ident x) (ident y) k = true ↔ meet f (ident x) (ident y) ≤ k := by
  have u := w.lower (k := k+1) (x := x) (y := y)
  simp only [byThen,w.height,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases g : k < a
  · rw [w.iff x y k g]
    constructor
    · rintro (v|⟨H,m,l,r,b⟩)
      · contradiction
      exact Nat.le_of_not_lt (fun e => Nat.not_lt.mpr b ((u.mp e).2 H m l r))
    · intro l
      right
      by_contra! e
      exact Nat.not_lt.mpr l (u.mpr ⟨g,e⟩)
  · have z := (w.lower (x := x) (y := y)).mp le_rfl
    exact iff_of_true (.inl g) (z.1.trans (not_lt.mp g))

omit [DecidableEq F] [Field F] in
theorem at_iff (x y : Node p r N) (k : ℕ) :
    exactly f (ident x) (ident y) k = true ↔ meet f (ident x) (ident y) = k := by
  simp only [exactly,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    ← Bool.not_eq_true,w.then_iff]
  omega

omit [DecidableEq F] [Field F] in
theorem eq_price (x y : Node p r N) (s : ℤ) :
    equalPrice f (ident x) (ident y) s = true ↔ s = 2*(meet f (ident x) (ident y):ℤ)+1 := by
  simp only [equalPrice,Bool.and_eq_true,decide_eq_true_eq,w.at_iff]
  omega

end Times

theorem fixed_byThen {f : X → File F} {x y k : X → ℕ}
    (h : Fixed F f) (l : Fixed F x) (r : Fixed F y) (v : Fixed F k) :
    Fixed F (fun i => byThen (f i) (x i) (y i) (k i)) := by
  have b := fixed_belongs h v l
  exact (v.lt h.fst.fst).neg.either
    ((b.eq (.num 0)).neg.both (b.eq (fixed_belongs h v r)))

theorem fixed_equal {f : X → File F} {x y : X → ℕ} {s : X → ℤ}
    (h : Fixed F f) (l : Fixed F x) (r : Fixed F y) (v : Fixed F s) :
    Fixed F (fun i => equalPrice (f i) (x i) (y i) (s i)) := by
  have k := v.clip.quot (.num 2)
  have a := fixed_byThen h l r k
  have b := fixed_byThen h l r (k.dec (.num 1))
  have e := v.sameInt (((Fixed.num 2).scale k.asInt).plus (.int 1))
  exact e.both (a.both ((k.eq (.num 0)).either b.neg))

end

end NR53.Ordinary.HI.Capture
