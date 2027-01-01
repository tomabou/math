import FastLDMI.Armed.Piece

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Tier.Sectional
variable {k : U} {i' j' : V}

def Follows (h : V) (q : V → ℤ) (i j : V) :=
  if i = h then q h ≤ q j else j = i

theorem follow_hub (z : Branch P (Isle.inside C) h q L l f b M)
    (v : Span (Isle.inside C) e) (a : e k = h)
    (n : fan k (f ∘ e) r s ≠ 0) : Follows h b.q (e r) (e s) := by
  simp only [Follows,← a,v.inj.eq_iff]
  by_cases d : r = k
  · subst r
    rw [fan,updateRow_apply,if_pos rfl] at n
    rw [if_pos rfl,a]
    exact z.ready.2 _ (v.mem _) n
  rw [fan,updateRow_apply,if_neg d,Matrix.one_apply] at n
  rw [if_neg d]
  exact (of_not_not fun u => n (if_neg u)).symm

theorem state_hub (z : Branch P (Isle.inside C) h q L l f b M)
    (v : Span (Isle.inside C) e) (d : e k = h) (J : Finset U) :
    (P.tile e q L).state J =
      Polar.basis (fan k (f ∘ e)) * (P.tile e b.q M).state J := by
  have u := z.low.unit v
  have g : L.submatrix e e * (M.submatrix e e)⁻¹ = fan k (f ∘ e) := by
    rw [z.map v k d,Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.mul_one]
  simp only [Table.state,Input.tile]
  rw [Stability.change_screen (M:=L.submatrix e e) u,g,Matrix.mul_assoc]

theorem Eyes.down (t : Eyes P D e q L r s) (z : Branch P (Isle.inside C) h q L l f b M)
    (v : Span (Isle.inside C) e) (a : Alt P.mat) (g : P.paired e (pull e D)) :
    ∃ r' s', Eyes P D e b.q M r' s' ∧ Follows h b.q (e r) (e r') ∧
      Follows h b.q (e s) (e s') := by
  obtain ⟨k,d⟩ := v.fill _ z.center
  have y := ordinary z.low v a
  have u := fan_unit (z.row v d).unit
  have w := t.2
  rw [state_hub z v d] at w
  obtain ⟨i,j,n,a,c,b⟩ := transfer (y.plane _) (y.even g) u t.1 w
  exact ⟨i,j,⟨n,b⟩,follow_hub z v d a,follow_hub z v d c⟩

theorem fee_piece (v : Span (Isle.inside C) e) (a : Below C D m h) :
    fee P D (Small.childIndex m e h) = fee P D e := by
  rw [fee_eq (Small.child_span v m h),fee_eq v]
  exact sum_subset (Small.smaller ..) fun i p n =>
    if_neg (fun x => n (Small.mem_part.mpr ⟨p,a i p x⟩))

theorem child_legal (v : Span (Isle.inside C) e) (t : Surface P (Isle.inside C) b M)
    (g : P.paired e (pull e D)) (h : V) :
    P.paired (Small.childIndex b.m e h) (pull (Small.childIndex b.m e h) D) := by
  intro i w
  obtain ⟨j,a,d,n⟩ := g i.val ((mem_pull ..).mpr ((mem_pull (Small.childIndex b.m e h) D i).mp w))
  have y : b.m (e j) = h := by rw [d,t.same (v.mem i.val)]; exact i.property
  exact ⟨⟨j,y⟩,(mem_pull ..).mpr ((mem_pull e D j).mp a),d,fun p => n (congrArg Subtype.val p)⟩


end
end FastLDMI.Armed
