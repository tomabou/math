import WLMI.Extension.Seal
import WLMI.Extension.Separation
import WLMI.Trials.OuterCandidate

/-! # Generating an alphabet without testing the characteristic

If the entries extend beyond any subfield containing all short Frobenius
orbits, a sum of a random subset of entries leaves this subfield with
probability at least one half. No membership tests are performed.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}

abbrev Coins (r n : ℕ) := Reduce.Mask (r*n+r*n)
def pack (A : Tab K r n) : Fin (r*n) → K :=
  fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
def readAll (x : Input K r n) := Half.join (pack x.1) (pack x.2.1)
def mix (f : Fin m → K) (v : Reduce.Mask m) := ∑ i, if v i then f i else 0
def randomWord (l : ℕ) (x : Input K r n) (v : Coins r n) :=
  Scalar.basis (nudge (mix (readAll x) v)) l

theorem crossing {S : Subfield K} {f : Fin m → K} (i : Fin m) (hi : f i ∉ S) (v : Reduce.Mask m)
    (h : mix f v ∈ S) : mix f (Reduce.flipAt i v) ∉ S := by
  intro hc
  have he : mix f (Reduce.flipAt i v) - mix f v =
      (if v i then -(f i) else f i) := by
    unfold mix
    rw [← sum_sub_distrib,sum_eq_single i]
    · cases hv : v i <;> simp [Reduce.flipAt,hv]
    · intro j _ hji; simp [Reduce.flipAt,hji]
    · simp
  have hg := S.sub_mem hc h
  rw [he] at hg
  cases hv : v i <;> simp [hv,hi] at hg

theorem leaves {x : Input K r n} {S : Subfield K} (h : ¬ Inside S x) :
    Fintype.card (Coins r n) ≤ 2*mass (fun v => mix (readAll x) v ∉ S) := by
  obtain ⟨i,hi⟩ : ∃ i, readAll x i ∉ S := by
    by_contra! he
    apply h
    intro j e
    have h₁ := he (Fin.castAdd (r*n) (finProdFinEquiv (j,e)))
    have h₂ := he (Fin.natAdd (r*n) (finProdFinEquiv (j,e)))
    simpa only [readAll,Half.joinL,Half.joinR,pack,Equiv.symm_apply_apply] using And.intro h₁ h₂
  have ht := LV.half _ _ (Reduce.flip_inv i) (crossing i hi)
  have hd := mass_compl (fun v => mix (readAll x) v ∈ S)
  rw [← hd]
  omega

theorem word_rich [Fact p.Prime] [CharP K p] {x : Input K r n}
    (h : ¬ Inside (Scalar.ground K p l) x) :
    Fintype.card (Coins r n) ≤ 2*mass (fun v => Distinct (randomWord l x v)) :=
  (leaves h).trans (Nat.mul_le_mul_left _ (mass_mono fun v hv => by
    rw [randomWord,nudge_outside hv]
    exact Scalar.rich.distinct (of_not_not fun hh => hv (Scalar.short hh))))

open Model.Build
variable [DecidableEq K]

def packCode : Build K (@pack K r n) (1+r*n*20) := by
  apply limit
  · unfold pack
    apply table
    apply Build.read
    · apply Build.read
      · scalar
      · apply MM.highIndex; scalar
    · apply MM.lowIndex; scalar
  · ring_nf; omega

def mixCode : Build K (fun z : (Fin m → K) × Reduce.Mask m => mix z.1 z.2)
    (3+m*40) := by
  apply limit
  · unfold mix
    apply MM.sigma
    apply branch
    · scalar
    · scalar
    · exact atom .kzero
  · norm_num; ring_nf; omega

def randomCode (l : ℕ) :
    Build K (fun z : Input K r n × Coins r n => randomWord l z.1 z.2)
      (1000*(r*n+1)+20*l) := by
  apply limit
  · exact (pair (Half.combine ((atom .fst).proj₁.seq packCode) ((atom .fst).proj₂.proj₁.seq packCode))
      (atom .snd)).seq (mixCode.seq (nudgeCode.seq (Scalar.basisCode l)))
  · ring_nf; omega

end WLMI.Uniform
end

/-! # Enough degree-d defining relations in prime characteristic

For prime d every element outside the prime field is a generator.
No polynomial factorization or recognition is part of the computation.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Module Polynomial
open scoped IntermediateField
variable [Fact p.Prime]

abbrev WordP (p d : ℕ) := Fin d → ZMod p
def Relation (c : WordP p d) {E : Type} [Field E] [Algebra (ZMod p) E] (x : E) :=
  x^d = ∑ i, algebraMap (ZMod p) E (c i)*x^i.val

def Guide (c : WordP p d) := ∃ x : GaloisField p d,
  LinearIndependent (ZMod p) (fun i : Fin d => x^i.val) ∧ Relation c x

theorem has_relation {E : Type} [Field E] [Algebra (ZMod p) E] [Finite E]
    (he : finrank (ZMod p) E = d) (hd : d.Prime)
    (x : E) (hx : x ∉ (algebraMap (ZMod p) E).range) :
    LinearIndependent (ZMod p) (fun i : Fin d => x^i.val) ∧ ∃ c : WordP p d, Relation c x := by
  have hv : (minpoly (ZMod p) x).natDegree ∣ d := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x),← he]
    exact ⟨_,(Module.finrank_mul_finrank (ZMod p) (ZMod p)⟮x⟯ E).symm⟩
  have hh := ((Nat.dvd_prime hd).mp hv).resolve_left (mt minpoly.natDegree_eq_one_iff.mp hx)
  have hi : LinearIndependent (ZMod p) (fun i : Fin d => x^i.val) := by
    rw [← hh]; exact linearIndependent_pow x
  let _ : NeZero d := ⟨hd.ne_zero⟩
  let v := basisOfLinearIndependentOfCardEqFinrank hi ((Fintype.card_fin d).trans he.symm)
  refine ⟨hi,v.equivFun (x^d),?_⟩
  have hh := v.sum_equivFun (x^d)
  simp only [Algebra.smul_def] at hh
  have hx (i : Fin d) : v i = x^i.val := by
    unfold v; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  simp only [hx] at hh
  exact hh.symm

def relationPoly (c : WordP p d) (E : Type) [Field E] [Algebra (ZMod p) E] : E[X] :=
  X^d - ∑ i, C (algebraMap (ZMod p) E (c i))*X^i.val

theorem relation_degree {E : Type} [Field E] [Algebra (ZMod p) E] (hd : 0 < d) (c : WordP p d) :
    (relationPoly c E).natDegree = d := by
  refine (natDegree_sub_eq_left_of_natDegree_lt ?_).trans (natDegree_X_pow _)
  rw [natDegree_X_pow]
  apply lt_of_le_of_lt (b:=d-1) _ (by omega)
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le ..).trans (by have := i.isLt; omega)

theorem Relation.root {E : Type} [Field E] [Algebra (ZMod p) E]
    {c : WordP p d} {x : E} (hc : Relation c x) (hd : 0 < d) :
    x ∈ (relationPoly c E).roots := by
  have hp : relationPoly c E ≠ 0 := fun h => by
    have := relation_degree (E:=E) hd c
    rw [h,natDegree_zero] at this; omega
  rw [mem_roots hp,Polynomial.IsRoot.def]
  simpa only [Relation,relationPoly,eval_sub,eval_pow,eval_X,eval_finsetSum,eval_mul,eval_C,sub_eq_zero] using hc

theorem many_guides (hd : d.Prime) :
    p^d ≤ 2*d*mass (Guide (p:=p) (d:=d)) := by
  classical
  let E := GaloisField p d
  let _ := Fintype.ofFinite E
  let S : Finset E := univ.image (algebraMap (ZMod p) E)
  let T := univ.filter (Guide (p:=p) (d:=d))
  let roots := fun c : WordP p d => (relationPoly c E).roots.toFinset
  have he : finrank (ZMod p) E = d := GaloisField.finrank p hd.ne_zero
  have hs : S.card ≤ p := card_image_le.trans (by rw [card_univ,ZMod.card])
  have ht (c : WordP p d) : (roots c).card ≤ d :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (relation_degree hd.pos c))
  have hu : univ ⊆ S ∪ T.biUnion roots := by
    intro x _
    by_cases hx : x ∈ (algebraMap (ZMod p) E).range
    · obtain ⟨y,hy⟩ := hx
      exact mem_union.mpr (.inl (mem_image.mpr ⟨y,mem_univ _,hy⟩))
    obtain ⟨hi,c,hc⟩ := has_relation he hd x hx
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,x,hi,hc⟩,
      Multiset.mem_toFinset.mpr (hc.root hd.pos)⟩))
  have hh : p^d ≤ p + d*T.card := by
    have hv : (#(univ : Finset E)) = p^d := by
      rw [card_univ,← Nat.card_eq_fintype_card]; exact GaloisField.card p d hd.ne_zero
    rw [← hv]
    apply (card_le_card hu).trans
    apply (card_union_le ..).trans
    exact Nat.add_le_add hs (card_biUnion_le.trans
      ((sum_le_sum (fun c _ => ht c)).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])))
  have hp := (Fact.out : p.Prime).two_le
  have hz : 2*p ≤ p^d := (Nat.mul_le_mul_right p hp).trans (by
    rw [← sq]; exact Nat.pow_le_pow_right (by omega) hd.two_le)
  have heq : mass (Guide (p:=p) (d:=d)) = T.card := by unfold mass T; congr
  rw [heq,mul_assoc]; omega

end WLMI.Uniform
end

/-! # Natural number coefficients of bounded binary length -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
variable {q : ℕ}

theorem truncate_aux (ha : a ≤ b) (hb : b ≤ a+p) (d : ℕ) :
    b*b^d ≤ b*a^d+d*p*b^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (b*a^d+d*p*b^d)*b := by rw [pow_succ b,← mul_assoc]; exact Nat.mul_le_mul_right _ ih
      _ ≤ b*a^d*(a+p)+(d*p*b^d)*b := by rw [add_mul]; gcongr
      _ ≤ b*a^d*a+b*b^d*p+(d*p*b^d)*b := by
        rw [mul_add]; exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))) _) _
      _ = _ := by ring

theorem squeeze (hp : 0 < p) (hb : 0 < b) (hh : 2*d*p ≤ b) :
    b^d ≤ 2*(p*(b/p))^d := by
  have hv := Nat.lt_mul_div_succ b hp
  rw [mul_add,mul_one] at hv
  have ht := truncate_aux (Nat.mul_div_le b p) hv.le d
  have hh' := Nat.mul_le_mul_right (b^d) hh
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [mul_assoc 2] at hh'
  rw [mul_assoc 2] at hh'
  rw [mul_left_comm]
  omega

abbrev Dice (d t : ℕ) := Fin d → Fin t
def reduce (p : ℕ) (c : Dice d t) : WordP p d := fun i => (c i).val

variable [Fact p.Prime]

def block (v : WordP p d) (w : Dice d (t/p)) : Dice d t := fun i =>
  ⟨(v i).val+p*(w i).val,by
    have hu := (Nat.mul_le_mul_left p (w i).isLt).trans (Nat.mul_div_le t p)
    rw [Nat.mul_succ] at hu; have := (v i).val_lt; omega⟩

@[simp] theorem block_reduce (v : WordP p d) (w : Dice d (t/p)) :
    reduce p (block v w) = v := by
  ext i
  simp [reduce,block]

theorem block_unique (v : WordP p d) (w : Dice d (t/p)) (i : Fin d) :
    (block v w i).val / p = (w i).val := by
  simp only [block,Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,Nat.div_eq_of_lt (v i).val_lt,zero_add]

theorem reduction_mass (P : WordP p d → Prop) (t : ℕ) :
    mass P * (t/p)^d ≤ mass (fun c : Dice d t => P (reduce p c)) := by
  classical
  let f : {v // P v} × Dice d (t/p) → {c : Dice d t // P (reduce p c)} :=
    fun z => ⟨block z.1.val z.2,by rw [block_reduce]; exact z.1.property⟩
  have hf : Injective f := by
    rintro ⟨⟨x,hx⟩,y⟩ ⟨⟨z,hz⟩,w⟩ h
    have he : block x y = block z w := congrArg Subtype.val h
    have hv := congrArg (reduce p) he
    rw [block_reduce,block_reduce] at hv
    subst z
    have : y = w := funext (fun i => Fin.ext ((block_unique x y i).symm.trans
      (by rw [he,block_unique])))
    subst w; rfl
  have hv := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hv
  simpa only [mass,← Fintype.card_subtype] using hv

abbrev Ticket (d : ℕ) := Dice d (2^(3*d))

def Good (p : ℕ) [Fact p.Prime] (c : Ticket d) := Guide (sealEquiv p d (reduce p c))

theorem enough_tickets (hd : d.Prime) (hp : p < 2^d) :
    Fintype.card (Ticket d) ≤ 4*d*mass (Good p (d:=d)) := by
  let t := 2^(3*d)
  have hn : 2*d*p ≤ t := by
    have ht := Nat.lt_two_pow_self (n:=d)
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow hd.ne_zero _) ht.le) hp.le).trans_eq (by
      unfold t; rw [← pow_add,← pow_add]; congr 1; omega)
  have hh := squeeze (Fact.out : p.Prime).pos (by unfold t; positivity) hn
  calc
    _ = t^d := by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    _ ≤ 2*(p*(t/p))^d := hh
    _ ≤ 2*(2*d*mass (Guide (p:=p) (d:=d))*(t/p)^d) := by rw [mul_pow]; gcongr; exact many_guides hd
    _ = 4*d*(mass (Guide (p:=p) (d:=d))*(t/p)^d) := by ring
    _ ≤ _ := by
      rw [mass_equiv (sealEquiv p d).symm (Guide (p:=p) (d:=d))]
      exact Nat.mul_le_mul_left _ (reduction_mass (fun v => Guide (sealEquiv p d v)) _)

end WLMI.Uniform
end

/-! # Transport of a defining equation to the subfield of short orbits -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Module

structure Generator (T E : Type) [Field T] [Field E] [Algebra T E] (c : Ticket d) where
  x : E
  b : Module.Basis (Fin d) T E
  powers : ∀ i, b i = x^i.val
  reduction : x^d = ∑ i, adjust ((c i).val:T) • b i

variable [Fact p.Prime] [NeZero d] {c : Ticket d}
open FiniteField

theorem extendGuide {T : Type} [Field T] [Finite T] [CharP T p] [Algebra (ZMod p) T]
    (hp : Good p c) (hc : d.Coprime (finrank (ZMod p) T)) :
    Nonempty (Generator T (Extension T p d) c) := by
  obtain ⟨x,hi,hx⟩ := hp
  have hd : finrank (ZMod p) (GaloisField p d) ∣ finrank (ZMod p) (Extension T p d) := by
    rw [GaloisField.finrank _ (NeZero.ne d),finrank_zmod_extension]; exact dvd_mul_left _ _
  obtain ⟨g⟩ := nonempty_algHom_of_finrank_dvd hd
  have he : finrank (ZMod p) g.fieldRange = d :=
    (AlgEquiv.ofInjectiveField g).toLinearEquiv.finrank_eq.symm.trans (GaloisField.finrank p (NeZero.ne d))
  have hs : g.fieldRange.LinearDisjoint T :=
    IntermediateField.LinearDisjoint.of_finrank_coprime (he.symm ▸ hc)
  let f := (AlgEquiv.ofInjectiveField g).toLinearEquiv
  have h₁ := hi.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective)
  have h₂ : LinearIndependent T (fun i : Fin d => (g x)^i.val) := by
    have ha := hs.linearIndependent_left h₁
    have hh : g.fieldRange.val ∘ (f.toLinearMap ∘ (fun i : Fin d => x^i.val)) =
        fun i : Fin d => g x ^ i.val := by
      funext i; exact map_pow g x i.val
    rw [← hh]; exact ha
  let b := basisOfLinearIndependentOfCardEqFinrank h₂ ((Fintype.card_fin d).trans
    (finrank_extension T p d).symm)
  have hb (i : Fin d) : b i = g x^i.val := by
    unfold b; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨⟨g x,b,hb,?_⟩⟩
  unfold Relation at hx
  rw [← map_pow,hx,map_sum]
  apply sum_congr rfl
  intro i _
  rw [hb,map_mul,map_pow,Algebra.smul_def]
  rw [g.commutes]
  simp only [sealEquiv_apply,reduce,adjust_map,map_natCast]

variable [CharP K p]
theorem generator (hd : d.Prime) (hl : l < d) (hg : Good p c) :
    Nonempty (Generator (Scalar.ground K p l) (Extension (Scalar.ground K p l) p d) c) := by
  let _ := ZMod.algebra (Scalar.ground K p l) p
  exact extendGuide hg (hd.coprime_iff_not_dvd.mpr fun h => hl.not_ge
    (hd.dvd_factorial.mp (h.trans (Scalar.rank_dvd _ _ _))))

end WLMI.Uniform
end

/-! # A companion matrix and successive columns for a multiplication map -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar
variable {T E : Type} [Field T] [Field E] [Algebra T E] {c : Ticket d}

def companion (T : Type) [Field T] (c : Ticket d) : Gauss.Sq T d :=
  Matrix.of fun i j => if j.val+1=d then adjust ((c i).val:T) else
    if i.val=j.val+1 then 1 else 0

def advance (c : Ticket d) (z : Raw T d) : Raw T d × Raw T d :=
  (z,(companion T c).mulVec z)

def actionTable (c : Ticket d) (z : Raw T d) : Gauss.Sq T d :=
  Matrix.of fun i j => produce (advance c) d z j i

def unit (T : Type) [Field T] (d : ℕ) : Raw T d := fun i => if i.val = 0 then 1 else 0

namespace Generator
variable (g : Generator T E c)

def root := (restore g.b).symm g.x

theorem companion_eq : companion T c = action g.root := by
  ext i j
  rw [companion,action,Matrix.of_apply,Matrix.of_apply]
  by_cases hj : j.val+1 = d
  · rw [ite_eq_left hj,load_def,map_mul,root,RingEquiv.apply_symm_apply,restore_single,g.powers,
      ← pow_succ',hj,g.reduction,← g.b.equivFun_symm_apply (fun i => adjust ((c i).val:T)),
      LinearEquiv.apply_symm_apply]
  · let k : Fin d := ⟨j.val+1,by omega⟩
    have h : g.root * single g.b j = single g.b k := by
      apply (restore g.b).injective
      rw [map_mul,root,RingEquiv.apply_symm_apply,restore_single,restore_single,g.powers,g.powers,
        ← pow_succ']
    rw [h,ite_eq_right hj,single,load_store]
    simp only [← Fin.val_inj]; rfl

theorem single_eq (j : Fin d) : single g.b j = g.root^j.val := by
  apply (restore g.b).injective
  rw [restore_single,map_pow,root,RingEquiv.apply_symm_apply,g.powers]

theorem unit_eq [NeZero d] : unit T d = load (1 : FieldVec g.b) := by
  have hz : single g.b 0 = 1 := by rw [g.single_eq,Fin.val_zero,pow_zero]
  rw [← hz,single,load_store]
  funext i; simp only [unit,← Fin.val_inj,Fin.val_zero]

theorem run_eq (m : ℕ) (z : FieldVec g.b) (j : Fin m) :
    produce (advance c) m (load z) j = load (z*g.root^j.val) := by
  induction m generalizing z with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [produce,advance]
    · have hh : (advance c (load z)).2 = load (g.root*z) := by
        rw [advance,g.companion_eq,action_vec]
      rw [produce,Fin.cons_succ,hh,ih,Fin.val_succ,pow_succ]
      congr 1; ring

theorem action_eq (z : FieldVec g.b) : actionTable c (load z) = action z := by
  ext i j
  simp only [actionTable,Matrix.of_apply,action,g.run_eq,g.single_eq]

end Generator
end WLMI.Uniform
end

/-! # Scalar programs using the short integer coefficients

All definitions up to the simulation lemmas are independent of the
characteristic and of any assertion that the chosen relation is good.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar
variable {T E : Type} [Field T] [Field E] [Algebra T E] {c : Ticket d}
open Model.Build Gauss
variable [DecidableEq T] {X : Type}

def unitCode (d : ℕ) : Build T (fun _ : X => unit T d) (1+d*30) := by
  apply Build.limit
  · unfold unit
    apply table
    exact Build.cond (nEq ((atom .snd).seq (atom .val)) (atom .nzero)) (atom .kone) (atom .kzero)
  · norm_num; ring_nf; omega

def inject (d : ℕ) (x : T) : Raw T d := fun i => x*unit T d i

def injectCode (d : ℕ) :
    Build T (inject (T:=T) d) (100*(d+1)^2) := by
  apply Build.limit
  · unfold inject
    apply table
    exact kmul (atom .fst) (Build.read (unitCode d) (atom .snd))
  · ring_nf; omega

def multiply (c : Ticket d) (v : Raw T d × Raw T d) :=
  (actionTable c v.1).mulVec v.2

def reciprocal (c : Ticket d) (x : Raw T d) :=
  ((actionTable c x)⁻¹).mulVec (unit T d)

namespace Generator

variable (g : Generator T E c)

theorem multiply_eq (x y : FieldVec g.b) :
    multiply c (load x,load y) = load (x*y) := by
  simp only [multiply,g.action_eq,action_vec]

theorem reciprocal_eq [NeZero d] (x : FieldVec g.b) :
    reciprocal c (load x) = load (x⁻¹) := by
  rw [reciprocal,g.action_eq,g.unit_eq,act_inv]

theorem inject_eq [NeZero d] (x : T) :
    inject d x = load (inclusion g.b x) := by
  unfold inject; rw [g.unit_eq,read_one,read_inclusion]

end Generator

end WLMI.Uniform
end
