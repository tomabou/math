import GMP.Cluster.Parity

/-!
# Formulas for the odd incident ranks

These identities hold also for empty paths, coincident endpoints and
all the padded incidence lists of the dummy attachment.
-/

namespace GMP.Cluster.Incidence

open GMP.Queries.Digit Finset Matrix

variable {s : Store} {N e x y z : ℕ} {W : ℕ → Bit}

theorem extract (f : ℕ) (ok : f ≤ N) (W : ℕ → Bit) :
    (∑ j : Ix N, if j.val = f then W j.val else 0) = W f := by
  let i : Ix N := ⟨f,Nat.lt_succ_of_le ok⟩
  have matchAt (j : Ix N) : j.val = f ↔ j = i := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [matchAt,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem mul_entry (g : Incidence s N) (hx : Valid (N+1) x)
    (z : Ix N) (hz : vtx z = x) (j : Ix N) (null : W 0 = 0) :
    incidence s N z j * W j.val =
      (if j.val = (links s x).1.1 then W j.val else 0) +
      (if j.val = (links s x).1.2.1 then W j.val else 0) +
      (if j.val = (links s x).1.2.2 then W j.val else 0) := by
  classical
  by_cases h : j.val = 0
  · simp [h,null]
  obtain ⟨ne₁,ne₂,ne₃⟩ := g.unique x hx
  simp only [incidence,h,ite_false,flag,hz,touches]
  by_cases first : j.val = (links s x).1.1
  · simp only [first,ne₁,ne₂,ite_true,ite_false,true_or,one_mul,add_zero]
  by_cases second : j.val = (links s x).1.2.1
  · have last : j.val ≠ (links s x).1.2.2 := by
      intro eq
      exact h (second.trans (ne₃ (second.symm.trans eq)))
    simp [second,show (links s x).1.2.1 ≠ (links s x).1.1 from Ne.symm ne₁,
      show (links s x).1.2.1 ≠ (links s x).1.2.2 from second ▸ last]
  simp only [first,second,ite_false,false_or,zero_add]
  split <;> simp

theorem multiply (g : Incidence s N) (x : Ix N) (null : W 0 = 0) :
    (incidence s N *ᵥ (fun j => W j.val)) x = odd s W (vtx x) := by
  let p := (links s (vtx x)).1
  have a := g.port _ (valid x) p.1 (.inl rfl)
  have b := g.port _ (valid x) p.2.1 (.inr (.inl rfl))
  have c := g.port _ (valid x) p.2.2 (.inr (.inr rfl))
  simp only [Matrix.mulVec,dotProduct,fun j => g.mul_entry (valid x) x rfl j null,
    sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (extract p.1 a W) (extract p.2.1 b W))
    (extract p.2.2 c W)

theorem sum_formula (g : Incidence s N) (null : W 0 = 0) (e : Ix N) :
    ∑ x : Ix N, dual s N e x * odd s W (vtx x) = W e.val := by
  have eq := congrFun (Matrix.mulVec_mulVec (fun j => W j.val) (dual s N) (incidence s N)) e
  rw [g.inverse,Matrix.one_mulVec] at eq
  exact (show _ = _ from sum_congr rfl (fun x _ =>
    congrArg (dual s N e x * ·) (g.multiply x null).symm)).trans eq

theorem even (g : Incidence s N) (null : W 0 = 0) :
    ∑ x : Ix N, odd s W (vtx x) = 0 := by
  simpa [dual,null] using g.sum_formula null 0

theorem recover (g : Incidence s N) (null : W 0 = 0) (he : Valid N e)
    (hy : Valid (N+1) y) :
    ∑ x : Ix N, crossing s e (vtx x) y * odd s W (vtx x) = W e := by
  let j : Ix N := ⟨e,Nat.lt_succ_of_le he.2⟩
  let b := rank N y hy
  have swap (x : Ix N) : crossing s e (vtx x) y = dual s N j x + dual s N j b := by
    rw [dual_sum s j x b (show e ≠ 0 from Nat.ne_of_gt he.1),vtx_rank]
  simp only [swap,add_mul,sum_add_distrib,g.sum_formula null,← Finset.mul_sum,g.even null,
    mul_zero,add_zero]
  rfl

theorem path_odd (g : Incidence s N) (hx : Valid (N+1) x)
    (hy : Valid (N+1) y) (hz : Valid (N+1) z) :
    odd s (fun e => crossing s e x y) z = flag (z = x) + flag (z = y) := by
  let a := rank N x hx
  let b := rank N y hy
  let c := rank N z hz
  have ca : c = a ↔ z = x := by
    rw [← injective.eq_iff (f := @vtx N),vtx_rank,vtx_rank]
  have cb : c = b ↔ z = y := by
    rw [← injective.eq_iff (f := @vtx N),vtx_rank,vtx_rank]
  have form (j : Ix N) : crossing s j.val x y = dual s N j a + dual s N j b := by
    by_cases zero : j.val = 0
    · simp [zero,crossing_zero g,dual,CharTwo.add_self_eq_zero]
    rw [dual_sum s _ a b zero,vtx_rank,vtx_rank]
  have eq := g.multiply (W := fun e => crossing s e x y) c (crossing_zero g _ _)
  rw [vtx_rank] at eq
  rw [← eq,Matrix.mulVec,dotProduct]
  simp only [form,mul_add,sum_add_distrib,← Matrix.mul_apply,g.dual_inverse,
    Matrix.one_apply,ca,cb,flag]

end GMP.Cluster.Incidence
