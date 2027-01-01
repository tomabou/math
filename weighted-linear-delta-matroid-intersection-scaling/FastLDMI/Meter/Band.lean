import FastLDMI.Meter.Rank

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {n k b : ℕ} {D : Finset V}

def bands (b : ℕ) :=
  ((range (b+1)).image (fun r => 2^r)) ∪ ((range (b+1)).image fun r => 3*2^r : Finset ℕ)

theorem bands_card (b : ℕ) : (bands b).card ≤ 2*(b+1) := by
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  apply Nat.add_le_add <;> exact card_image_le.trans (card_range _).le

theorem band_pos (a : k ∈ bands b) : 0 < k := by
  rcases mem_union.mp a with e|e <;> obtain ⟨r,_,rfl⟩ := mem_image.mp e <;> positivity

theorem band_near (p : 0 < n) (s : n ≤ 2^b) :
    ∃ k ∈ bands b, k ≤ n ∧ 2*n < 3*k := by
  let r := Nat.log 2 n
  have a : 2^r ≤ n := Nat.pow_log_le_self _ p.ne'
  have t : n < 2^r * 2 := by simpa [pow_succ,r] using Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have c : r ≤ b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (a.trans s)
  by_cases v : 2*n < 3*2^r
  · exact ⟨2^r, mem_union.mpr (.inl (mem_image.mpr ⟨r,mem_range.mpr (by omega),rfl⟩)),a,v⟩
  have g : 0 < r := by
    by_contra! y
    have : 2^r = 1 := by rw [show r=0 by omega,pow_zero]
    omega
  have e : 2^r = 2^(r-1) * 2 := by
    conv => lhs; rw [← Nat.sub_add_cancel g, pow_succ]
  refine ⟨3*2^(r-1),mem_union.mpr (.inr (mem_image.mpr
    ⟨r-1,mem_range.mpr (by omega),rfl⟩)),by omega,by omega⟩

theorem rank_too_large (s : C.card < k) : rank C x i k = 0 :=
  rank_zero ((card_filter_le _ _).trans_lt s)

theorem rank_scope (a : 0 < k) (s : C ⊆ D)
    (w : ∀ j ∈ C, joint x i j = joint y i j)
    (v : ∀ j ∈ D, j ∉ C → joint y i j = 0) :
    rank C x i k = rank D y i k := by
  have e (t : ℤ) (p : 0 < t) : width C x i t = width D y i t := by
    unfold width
    congr 1
    ext j
    by_cases b : j ∈ C
    · simp [w j b,b,s b]
    by_cases d : j ∈ D
    · simp [b,d,v j d b,p.not_ge]
    simp [b,d]
  apply le_antisymm
  · simpa using rank_mono (x:=y) (y:=x) (C:=D) (D:=C) (i:=i) a (le_refl (0:ℤ))
      (fun t p => by rw [sub_zero,e t p])
  simpa using rank_mono (x:=x) (y:=y) (C:=C) (D:=D) (i:=i) a (le_refl (0:ℤ))
    (fun t p => by rw [sub_zero,e t p])


end
end FastLDMI.Meter
