import GMP.Near.Micro.Safe

/-!
# The eager predecessor lookup stays bounded on arbitrary thresholds

`Pred.safeFormula` computes the two rank probes before returning the
entire length on a threshold beyond the key universe. Here both table
addresses are proved in range even on that path. The endpoints from
the tentative neighbor reads can be arbitrary. This includes empty
sequences, missing neighbors and all equality cases.
-/

namespace GMP.Near.Micro.Outside

open GMP.Near.Fixed GMP.Queries.Digit

/-- The difference of the low n bits is zero or a power below the limit. -/
theorem power (n x y : ℕ) : peak n x y = 0 ∨ ∃ d < n, peak n x y = 2^d := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [peak_succ]
    split
    · rcases ih with eq|⟨d,h,e⟩
      · exact .inl eq
      exact .inr ⟨d,Nat.lt_succ_of_lt h,e⟩
    exact .inr ⟨n,Nat.lt_succ_self _,rfl⟩

theorem clipped (n m x y : ℕ) : ∃ d ≤ n, scale n m x y = radix d m := by
  rcases power n x y with eq|⟨d,h,e⟩
  · exact ⟨n,le_rfl,by simp [scale,eq]⟩
  exact ⟨d+1,h,by rw [scale,e,← Nat.pow_succ,radix_mod h]⟩

/-- This bound uses no assumption linking either neighbor to a sorted array. -/
theorem correction (n a m x i l r : ℕ) : adjust n a m x i l r ≤ radix n m := by
  rw [adjust]
  split
  · exact (Nat.div_mul_le_self _ _).trans (short_lt _ _ _).le
  split
  · obtain ⟨d,h,e⟩ := clipped n m r x
    rw [e]
    exact raise_le h _ _
  exact (short_lt _ _ _).le

variable {s k a A : ℕ} {c : Pred.Catalog} {p : Word} {u : ℕ → ℕ}

/-- For every partial scan, bound the running place value, shortened
word, shortening radix and highest differing bit by the common sentinel. -/
theorem chunks {t : Tile} (data : Built s t) (x y : ℕ) {i : ℕ} (hi : i ≤ k) :
    let z := ((stampFormula i).run (t,x,y)).1
    z.1 ≤ 2^(s*k) ∧ z.2.1.1 < z.2.1.2 ∧ z.2.1.2 ≤ z.1 ∧ z.2.2 < z.1 := by
  rw [(stampFormula i).value,data.stamp]
  simp only [result,pack_radix]
  exact ⟨Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi),
    short_lt _ _ _,radix_le _ _,peak_lt _ _ _⟩

def Access (g : Guide.Lookup) (a w t i : ℕ) : Prop :=
  Guide.location g.1 a w t < g.2.size ∧ i = Guide.rank g a w t ∧ i ≤ a

theorem lookup (data : Pred.Valid s A c) (ok : Pred.Prepared (s*k) A a u p)
    {t : ℕ} (ht : t ≤ radix (s*k) p.1) :
    Access c.2 a p.2 t (Guide.rank c.2 a p.2 t) := by
  have small : t < 2^(A+1) := (ht.trans ok.index.range).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le ok.size))
  refine ⟨?_,rfl,?_⟩
  · rw [data.rank.header,data.rank.table.size]
    have word : p.2 < (2^(A+1))^A := ok.exact.trans_lt (Guide.book_lt ok.index ok.size)
    exact (Guide.decode (s := Guide.header A) ok.size word small).1
  · rw [ok.exact]
    exact (data.rank.lookup ok.index ok.size _ ht).le

/-- The code performs both candidate rank probes within the table.
The second probe is valid for any tentative neighboring keys. -/
theorem both (data : Pred.Valid s A c) (ok : Pred.Prepared (s*k) A a u p)
    (x l r : ℕ) :
    let q : Pred.Probe := (c,p.1,p.2,a,x)
    let i := Pred.initial k q
    let j := Pred.compute k (q,Pred.hint a x i l r)
    Access c.2 a p.2 (short (s*k) p.1 x) i ∧
      Access c.2 a p.2 (adjust (s*k) a p.1 x i l r) j := by
  dsimp only
  rw [Pred.compute_eq data.chips,Pred.initial_eq data.chips]
  exact ⟨lookup data ok (short_lt _ _ _).le,lookup data ok (correction _ _ _ _ _ _ _)⟩

/-- A speculative neighbor read can be at the end of its block. Every
neighbor that passes the corresponding guard is strictly inside it. -/
theorem neighbors (data : Pred.Valid s A c) (ok : Pred.Prepared (s*k) A a u p)
    (x b : ℕ) :
    let i := Pred.initial k (c,p.1,p.2,a,x)
    b+(i-1) ≤ b+a ∧ b+i ≤ b+a ∧
    (0 < i → b+(i-1) < b+a) ∧ (i < a → b+i < b+a) := by
  have h := (both data ok x 0 0).1.2.2
  dsimp only at h ⊢
  omega

/-- Every threshold gives the intended boundary. Even the intermediate
count, before selecting the out-of-range result, lies in [0,a]. -/
theorem eager {X : Type} {v : X → ℕ → ℕ} (f : Formula Bit (fun z : X × ℕ => v z.1 z.2))
    (k : ℕ) : ∃ C, ∀ {x : X} {s A a t : ℕ} {c : Pred.Catalog} {p : Word},
      Pred.Valid s A c → Pred.Prepared (s*k) A a (v x) p →
      let z : Pred.Pad X := ((c,p.1,p.2,a,t),x)
      let r := (Pred.safeFormula k f).run z
      Boundary a (v x) t r.1 ∧ r.2 ≤ C ∧ Pred.access k v z ≤ a := by
  obtain ⟨C,bound⟩ := (Pred.safeFormula k f).bounded
  refine ⟨C,?_⟩
  intro x s A a t c p data ok z r
  refine ⟨?_,bound _,?_⟩
  · dsimp only [r,z]
    rw [(Pred.safeFormula k f).value]
    exact ok.safe data
  let i := Pred.initial k z.1
  exact (both data ok t (v x (i-1)) (v x i)).2.2.2

end GMP.Near.Micro.Outside


