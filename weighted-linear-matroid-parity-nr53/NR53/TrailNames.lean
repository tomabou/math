import NR53.TrailStep
import NR53.WireArrange

/-! Extension depends only on the signs, supports and alternating matrix. Row sites also keep the parity of their effective prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical

section
variable {F I V E U : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}
variable {Z : Table F p h V} {D : Trail V} {g : ↥J × Bool ≃ Fin r}
namespace Table
variable (q : Z.Interior D A J w)

section

include q

def unpriced (Z : Table F p h V) : Table F p h V :=
  {Z with fee := fun _ => 0, cuts := ⟨Z.cuts.part,fun _ => 0⟩}

theorem Interior.unpriced_exact :
    Z.unpriced.Exact A J (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨q.fits.realSide,fun _ => rfl,q.fits.together,q.fits.signs,q.fits.across,
    fun _ => by simp [unpriced],q.fits.split,q.fits.nested,q.fits.alt,?_⟩,
    q.row,fun _ => by simp,fun _ => by simp [unpriced,Cuts.depth],q.bases⟩
  intro x y u
  exact ⟨(q.fits.legal x y u).1,by simp [unpriced,Cuts.dist]⟩

theorem Interior.extension (g : ↥J × Bool ≃ Fin r) : Extension A (Z.matrix g) :=
  q.unpriced_exact.extension g

theorem Interior.fixed (x : Fin (r+h+h)) :
    Z.fixedSite (Z.atRow g x) := by
  obtain ⟨i,rfl⟩ := (arrange g h).surjective x
  rw [row_at]
  rcases i with ⟨i,b⟩|⟨e,b⟩
  · exact Or.inl ((q.fits.realSide _).trans (ite_eq_left i.property))
  exact Or.inr ⟨e,b,rfl⟩

theorem Interior.distance (x y : Fin (r+h+h)) :
    (Z.dual g).dist x y = D.dist (Z.atRow g x) (Z.atRow g y) :=
  (Table.distance x y).trans (q.fits.dist _ _ (q.fixed x) (q.fixed y))

theorem Interior.coherent (g : ↥J × Bool ≃ Fin r) : Coherent (Z.dual g) univ := by
  intro x _ y _
  rw [Table.distance]
  change Even (-Z.fee (Z.atRow g x) + -Z.fee (Z.atRow g y) +
    Z.cuts.dist (Z.atRow g x) (Z.atRow g y))
  obtain ⟨t,e⟩ := Z.cuts.even_walk (Z.atRow g x) (Z.atRow g y)
  have a := q.even (Z.atRow g x)
  have b := q.even (Z.atRow g y)
  rw [← q.fits.depth _ (q.fixed x)] at a
  rw [← q.fits.depth _ (q.fixed y)] at b
  rw [Int.even_iff]
  omega

end

/-! The two-leg inequality uses the original location of the column pair and distances between the projected row sites. -/
section

include q

theorem Interior.leg (i : Fin p) (b : Bool) (x : Fin (r+h+h))
    (u : Z.matrix g x (Fin.castAdd h i,b) ≠ 0) :
    (Z.dual g).price x + D.dist (Z.atRow g x) (Z.names.first (i,b)) ≤
      if i ∈ J then -Z.fee (Z.names.first (i,b)) else Z.fee (Z.names.first (i,b)) := by
  change (Z.matrix g).col (Fin.castAdd h i,b) x ≠ 0 at u
  change -Z.fee (Z.atRow g x) + _ ≤ _
  by_cases a : i ∈ J
  · rw [basis_col (i := ⟨i,a⟩)] at u
    rw [unit_hit u,row_at,place,ite_eq_left a,D.self]
    simp
  rw [empty_col i a] at u
  have e := (q.fits.legal _ _ (vector_hit u)).2
  rw [ite_eq_right a]
  omega

theorem Interior.two (i : Fin p) (x y : Fin (r+h+h))
    (a : Z.matrix g x (Fin.castAdd h i,false) ≠ 0)
    (b : Z.matrix g y (Fin.castAdd h i,true) ≠ 0) :
    (Z.dual g).price x + (Z.dual g).price y + (Z.dual g).dist x y ≤ 2*w i := by
  rw [q.distance]
  have j := D.joint (q.fits.paired (i,false) (i,true) rfl) (Z.atRow g x) (Z.atRow g y)
  have u := q.leg i false x a
  have y' := q.leg i true y b
  have z := q.sum_price i
  by_cases t : i ∈ J <;> simp only [t,↓reduceIte] at u y' z <;> omega

theorem Interior.required (e : Fin h) (x : Fin (r+h+h))
    (a : Z.matrix g x (Fin.natAdd p e,false) ≠ 0) :
    (Z.dual g).price x + (Z.dual g).price (Fin.natAdd (r+h) e) +
      (Z.dual g).dist x (Fin.natAdd (r+h) e) ≤ 0 := by
  change (Z.matrix g).col (Fin.natAdd p e,false) x ≠ 0 at a
  rw [forced_col] at a
  have m := (q.fits.legal _ _ (vector_hit a)).2
  rw [q.distance]
  change -Z.fee (Z.atRow g x) + -Z.fee (Z.atRow g (Fin.natAdd (r+h) e)) + _ ≤ 0
  rw [private_at]
  omega

end

/-! Each auxiliary pair witnesses exactly its own compressed edge. Summing over rows gives the sharp lower bound. -/
section

include q

theorem Interior.nested (g : ↥J × Bool ≃ Fin r) : (Z.dual g).Nested := by
  intro e f
  rcases q.fits.nested e f with a|a|a
  · exact Or.inl fun _ b => (side_mem _ _).mpr (a ((side_mem _ _).mp b))
  · exact Or.inr (Or.inl fun _ b => (side_mem _ _).mpr (a ((side_mem _ _).mp b)))
  exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun _ x y =>
    Set.disjoint_left.mp a ((side_mem _ _).mp x) ((side_mem _ _).mp y)))

theorem Interior.same (i : Fin p) (b c : Bool) :
    Z.cuts.Together (Z.names.first (i,b)) (Z.names.first (i,c)) :=
  q.fits.together _ _ rfl

theorem Interior.attained (g : ↥J × Bool ≃ Fin r) : Weak.lower (Z.dual g) = 2*cost w J := by
  change (∑ x, -Z.fee (Z.atRow g x)) + (∑ e, (Z.cuts.len e : ℤ)) = 2*cost w J
  rw [sum_neg_distrib,sum_actual g Z.fee]
  have a (i : ↥J) : Z.fee (Z.names.first (i.val,true)) +
      Z.fee (Z.names.first (i.val,false)) = -(2*w i.val) := by
    rw [add_comm,q.sum_price,ite_eq_left i.property]
  have b (e) : Z.fee (Z.names.extra e true) + Z.fee (Z.names.extra e false) = Z.cuts.len e := by
    rw [add_comm,q.fits.raised]
  simp only [a,b,sum_neg_distrib,← mul_sum,cost]
  rw [← sum_finset_coe w J,neg_add_rev,neg_neg,add_comm _ (∑ e, (Z.cuts.len e : ℤ)),
    ← add_assoc,add_neg_cancel,zero_add]
  rfl

theorem Interior.odd (g : ↥J × Bool ≃ Fin r) : (Z.dual g).oddSides univ := by
  intro e _
  let f := fun x => if x ∈ Z.cuts.part e then 1 else (0:ℕ)
  have c : ((Z.dual g).side e).card = ∑ x, f (Z.atRow g x) := by
    simp [dual,f]
  have a (i : ↥J) : f (Z.names.first (i.val,true)) + f (Z.names.first (i.val,false)) =
      2 * f (Z.names.first (i.val,false)) := by
    simp only [f,q.same i.val true false e,two_mul]
  have b (j) : f (Z.names.extra j true) + f (Z.names.extra j false) =
      2 * (if j = e then 0 else f (Z.names.extra j false)) + (if j = e then 1 else 0) := by
    by_cases u : j = e
    · have t := (q.fits.split j e).not.mpr (not_not.mpr u)
      by_cases d : Z.names.extra j true ∈ Z.cuts.part e <;> simp_all [f]
    simp only [f,(q.fits.split j e).mpr u,ite_eq_right u,add_zero,two_mul]
  rw [Prices.parity,univ_inter,c,sum_actual g f]
  simp only [a,b,sum_add_distrib,← mul_sum]
  rw [sum_ite_eq' univ e,ite_eq_left (mem_univ e)]
  omega

end

/-! Only the projected cuts are passed to the next digit. The full trail witness is unnecessary at execution time. -/
section

include q

theorem Interior.weak (g : ↥J × Bool ≃ Fin r) :
    Weak (Z.matrix g) (Extra.pay h (fun i => 2*w i)) (Z.dual g) := by
  refine ⟨q.odd g,?_⟩
  intro i x y m
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i|e
  · change minor2 (Z.matrix g) (Fin.castAdd h i) x y ≠ 0 at m
    change _ ≤ Extra.pay h _ (Fin.castAdd h i)
    rw [Extra.pay_first]
    unfold minor2 at m
    by_cases b : Z.matrix g x (Fin.castAdd h i,false) * Z.matrix g y (Fin.castAdd h i,true) = 0
    · rw [b,zero_sub,neg_ne_zero] at m
      obtain ⟨u,z⟩ := mul_ne_zero_iff.mp m
      rw [add_comm ((Z.dual g).price x),Prices.dist_comm]
      exact q.two i y x z u
    exact q.two i x y (mul_ne_zero_iff.mp b).1 (mul_ne_zero_iff.mp b).2
  change _ ≤ Extra.pay h _ (Fin.natAdd p e)
  rw [Extra.pay_last]
  rcases (Z.neat g).oriented e x y m with ⟨rfl,z⟩|⟨rfl,z⟩
  · exact q.required e x z
  rw [add_comm ((Z.dual g).price _),Prices.dist_comm]
  exact q.required e y z

theorem Interior.sheet (b : CompletePairs A J) (g : ↥J × Bool ≃ Fin r) :
    Sheet A w J (Z.matrix g) (Z.dual g) :=
  ⟨b,q.extension g,Z.neat g,q.weak g,q.attained g,q.nested g,q.coherent g⟩

end

end Table
end

/-! Changing row and column addresses of the auxiliary pairs does not affect the full distance witness. -/
section
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}
variable {Z : FieldBook F I E V} {s u : I → ℤ} {root : I → I}
  {f : Fin p × Bool ≃ I} {d : Fin h ≃ E}
variable {D : Trail V}
namespace FieldBook

theorem Projected.row_one (q : Z.Projected D s root) (e : Fin h) :
    (Z.read f d).side ((Z.read f d).names.extra e false) = 1 := by
  change Z.side (Z.names.extra (d e) (Z.turn (d e) false)) = 1
  rcases q.signs (d e) with v|v
  · simp [turn,v]
  simp [turn,v,q.across]

theorem fixed_read {x : V} (a : (Z.read f d).fixedSite x) : Z.fixedSite x := by
  rcases a with b|⟨e,u,rfl⟩
  · exact Or.inl b
  exact Or.inr ⟨d e,Z.turn (d e) u,rfl⟩

theorem Projected.reindex (q : Z.Projected D s root) (d : Fin h ≃ E)
    (side : ∀ i, s (f i) = basisSide J i)
    (pair : ∀ i k, pairTag i = pairTag k → root (f i) = root (f k)) :
    (Z.read f d).Projected D (basisSide J) pairTag := by
  refine ⟨fun i => (q.realSide (f i)).trans (side i),
    fun i k e l => q.together (f i) (f k) (pair i k e) (d l),
    fun i k e => q.paired _ _ (pair i k e),fun e => Or.inl (q.row_one e),?_,?_,?_,fun e k => q.nested (d e) (d k),q.alt,q.legal,?_,?_⟩
  · intro e
    change Z.side (Z.names.extra (d e) (Z.turn (d e) true)) =
      -Z.side (Z.names.extra (d e) (Z.turn (d e) false))
    simp only [turn]
    split <;> simp [q.across]
  · intro e
    change Z.fee (Z.names.extra (d e) (Z.turn (d e) false)) +
      Z.fee (Z.names.extra (d e) (Z.turn (d e) true)) = Z.cuts.len (d e)
    simp only [turn]
    split
    · exact q.raised _
    rw [add_comm]
    exact q.raised _
  · intro e k
    change (Z.names.extra (d e) (Z.turn (d e) false) ∈ Z.cuts.part (d k) ↔
      Z.names.extra (d e) (Z.turn (d e) true) ∈ Z.cuts.part (d k)) ↔ e ≠ k
    have z := (q.split (d e) (d k)).trans (not_congr d.injective.eq_iff)
    simp only [turn]
    split
    · exact z
    exact iff_comm.trans z
  · intro x v
    rw [read_depth]
    exact q.depth x (fixed_read v)
  intro x y a b
  rw [read_dist]
  exact q.dist _ _ (fixed_read a) (fixed_read b)

end FieldBook
end

end NR53.Phys
