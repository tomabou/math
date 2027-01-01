import FastLDMI.Tier.Entry

/-!
# Remaining room above a held component

The depth calculation stops at the first held edge. It does not enter
an older snapshot or charge a second time for underlying records.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}

def Pinned (Y : Bin V K) (C : V → Prop) (h : V) :=
  ∀ i, C i → Y.owner i = some h

def Guard (Y : Bin V K) (C : V → Prop) (h : V) (t : Twig V K) (u : ℤ) : Prop := by
  classical
  exact match t with
  | .point | .pair .. => True
  | .fork l _ x g =>
    if Pinned Y C h then u < l else
      ∀ i, C i → Guard Y (region C x.m (x.m i)) (x.m i) (g (x.m i)) (u-l)

def Clear (Y : Bin V K) (C : V → Prop) (x : Store V K) (u : ℤ) :=
  ∀ i, C i → Guard Y (region C x.m (x.m i)) (x.m i) (x.nodes (x.m i)) u

omit [Fintype V]
section
omit [DecidableEq V] [Field K]

theorem Guard.mono {m n : ℤ} (v : Guard Y C h t m) (e : n ≤ m) :
    Guard Y C h t n := by
  induction t generalizing C h m n with
  | point | pair => trivial
  | fork l f x c ih =>
    rw [Guard] at v ⊢
    split at v <;> rename_i p
    · rw [if_pos p]; exact lt_of_le_of_lt e v
    rw [if_neg p]
    exact fun i y => ih _ (v i y) (by omega)

theorem Guard.lift {m n k : ℤ} (v₀ : Guard Y C h (.fork l f x c) m)
    (e : n-l-k ≤ m-l) (v : V → K) :
    Guard Y C h (.fork (l+k) v x c) n := by
  rw [Guard] at v₀ ⊢
  split at v₀ <;> rename_i p
  · rw [if_pos p]; omega
  rw [if_neg p]
  exact fun i y => (v₀ i y).mono (by omega)

theorem Guard.pinned (v : Guard Y C h (.fork l f x c) δ) (p : Pinned Y C h) : δ < l := by
  rw [Guard,if_pos p] at v
  exact v

theorem Guard.below (v : Guard Y C h (.fork l f x c) δ) (p : ¬Pinned Y C h) :
    Clear Y C ⟨x,c⟩ (δ-l) := by
  rw [Guard,if_neg p] at v
  exact v

theorem Guard.of_below {k : ℤ} (v : Clear Y C ⟨x,c⟩ k)
    (p : ¬Pinned Y C h) (e : δ-l ≤ k) :
    Guard Y C h (.fork l f x c) δ := by
  rw [Guard,if_neg p]
  exact fun i m => (v i m).mono e


end
theorem Cache.separated (a : Cache P Y C u M)
    (split : ∃ i, C i ∧ u.m i ≠ u.m h) : ¬Pinned Y C h := by
  rintro pin
  obtain ⟨i,w,n⟩ := split
  exact n ((a.stored i w).inside ⟨w,rfl⟩ (pin _ w)).2.symm

theorem Sheet.trim (a : Sheet P C x M) (v : PartOf x.m C D) :
    Sheet P D x M := by
  refine ⟨fun _ h => a.fixed _ (v.1 _ h),fun _ h => ?_,
    fun i j p m => a.block _ _ (v.1 _ p) (v.1 _ m),
    fun i j p m => a.price _ _ (v.1 _ p) (v.1 _ m),
    fun i j p m => a.skew _ _ (v.1 _ p) (v.1 _ m),
    fun i p => a.diag _ (v.1 _ p),
    fun i j p m => a.border _ _ (v.1 _ p) (v.1 _ m)⟩
  rw [v.region_eq h]; exact a.faces _ (v.1 _ h)

theorem Cache.trim (a : Cache P Y C u M) (v : PartOf u.m C D) :
    Cache P Y D u M := by
  refine ⟨a.toSheet.trim v,fun i h => ?_⟩
  rw [v.region_eq h]; exact a.stored _ (v.1 _ h)

omit [Field K] in
theorem Clear.trim (a : Clear Y C u δ) (v : PartOf u.m C D) :
    Clear Y D u δ := by
  intro i h
  rw [v.region_eq h]
  exact a _ (v.1 _ h)

end
end FastLDMI.Tier
