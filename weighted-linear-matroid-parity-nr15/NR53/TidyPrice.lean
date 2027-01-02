import NR53.TidyMask
import NR53.TidyTree
import NR53.Assemble
import NR53.TidyWord

/-! The projected child contacts are confined, local and legal under all changes away from the child. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}

theorem row_zero (g : ∀ j, K.val (axis F i) (axis F j) = 0) :
    K.val (axis F i) = 0 := by
  apply LinearMap.ext
  intro y
  have e : ∑ k, y k • axis F k = y := Contacts.expand y
  rw [← e,map_sum]
  simp [g]

theorem inner_out (u : i ∉ α.zone) : (innerBlock α K).val (axis F i) = 0 := by
  apply row_zero
  intro j
  rw [inner_at,ite_eq_right (fun v => u (Structure.member v).1)]

theorem outer_out (u : K.val (axis F i) = 0) : (outerBlock α K).val (axis F i) = 0 := by
  apply row_zero
  intro j
  simp [outer_at,u]

theorem inner_remote (α : Structure I) (K : Form F V) : Remote (pairing (innerBlock α K)) α.zone := by
  intro i e x
  rw [pairing_apply,pairing_apply,basisElt,Form.expand,inner_out e,map_zero,
    LinearMap.zero_apply,add_zero]

theorem inner_fine (m : Legal p s (innerBlock α K))
    (e : ∀ i ∈ α.zone, p i = q i ∧ s i = t i) : Legal q t (innerBlock α K) := by
  intro i j d
  have v : α.together i j := by
    by_contra u
    rw [inner_at,ite_eq_right u] at d
    contradiction
  obtain ⟨a,b⟩ := Structure.member v
  rw [← (e i a).1,← (e i a).2,← (e j b).1,← (e j b).2]
  exact m _ _ d

theorem inner_sub (d : ∀ i j, β.together i j → α.together i j)
    (m : Legal p s (innerBlock α K)) : Legal p s (innerBlock β K) := by
  intro i j h
  apply m
  rw [inner_at] at h ⊢
  split at h
  next v => rwa [ite_eq_left (d _ _ v)]
  · contradiction

theorem inner_join (d : Disjoint α.zone β.zone) (K : Form F V) :
    innerBlock (.merge α β) K = (innerBlock α K).plus (innerBlock β K) := by
  classical
  apply form_ext
  intro i j
  change _ = (innerBlock α K).val _ _ + (innerBlock β K).val _ _
  rw [inner_at,inner_at,inner_at,Structure.together]
  by_cases v : α.together i j
  · have z : ¬ β.together i j := fun k =>
      Set.disjoint_left.mp d (Structure.member v).1 (Structure.member k).1
    simp [v,z]
  · simp [v]

/-! The full operator for a joint correction is the product of corrected children. Empty and ordinary leaves take no correction. -/
def Cleaned (r : Bool) (α : Structure I) (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q B, Clean r α π p s Q B ∧ ∀ z, B z = (innerBlock α K).C (A₀ z)

theorem Cleaned.merge (a : Cleaned r α π p s A₀ K) (b : Cleaned r β π p s C₀ K)
    (d : Disjoint α.zone β.zone) : Cleaned r (.merge α β) π p s (A₀.trans C₀) K := by
  obtain ⟨_,A₁,g,h⟩ := a
  obtain ⟨_,C₁,u,v⟩ := b
  refine ⟨_,_,.merge g u d,?_⟩
  intro z
  rw [inner_join d,Form.combine,LinearEquiv.trans_apply,LinearEquiv.trans_apply,h]
  have y : WithinAxes (pairing (innerBlock α K)) α.zone := by
    intro S e x m
    exact m.contract _
  have c := u.built.confined.commute d.symm y (inner_remote _ _) (A₀ z)
  rw [pairing_apply,pairing_apply,v] at c
  rw [← c,← Form.combine,← Form.combine]
  congr 2
  apply form_ext
  intro i j
  exact add_comm _ _

theorem clean_empty (K : Form F V) (r : Bool) (π p s : I → ℤ) :
    Cleaned r .void π p s (LinearEquiv.refl F D) K := by
  have a : innerBlock .void K = Contacts.emptyForm := by
    apply form_ext
    intro i j
    rw [inner_at,ite_eq_right (by simp [Structure.together])]
    rfl
  refine ⟨_,_,.void,?_⟩
  intro x
  rw [a,Contacts.empty]

theorem clean_pair (m : Legal p s (innerBlock (.pair j i) K)) (o : ∀ i, s i % 2 = 1)
    (n : i ≠ j) (y : ∀ k ∈ ({j,i} : Set I), π k = p k) (a : s j = s i) :
    Cleaned r (.pair j i) π p s (LinearEquiv.refl F D) K := by
  have t (k) (u : k ∈ ({j,i} : Set I)) : s k = s i := by
    simp at u
    rcases u with rfl | rfl
    · exact a
    · rfl
  have h : innerBlock (.pair j i) K = Contacts.emptyForm := by
    apply form_ext
    intro k l
    change _ = 0
    by_contra d
    have e := (m _ _ d).2
    rw [inner_at] at d
    split at d
    next v =>
      obtain ⟨c,b⟩ := Structure.member v
      have := o i
      rw [t _ c,t _ b] at e
      omega
    · contradiction
  refine ⟨_,_,.pair n y o,?_⟩
  intro x
  rw [h,Contacts.empty]

/-! Returning an internal block to the formation side without modifying directions outside the branch. -/
theorem give_back (m : ∀ i ∉ L, A.val (axis F i) = 0)
    (n : ∀ i ∉ L, K.val (axis F i) = 0)
    (e : j ∈ L) (r : ∀ i ∉ L, v i = 0) :
    ∀ i ∉ L, (A.plus (K.pull (rebase j v))).val (axis F i) = 0 := by
  intro i d
  have f : j ≠ i := by rintro rfl; exact d e
  apply row_zero
  intro k
  change A.val _ _ + (K.pull (rebase j v)).val _ _ = _
  rw [rebase_entry,m _ d,n _ d]
  simp [offset,r _ d,axis,f]

theorem out_zero (α : Structure I) (A : Form F V) :
    ∀ i k, α.together i k → (outerBlock α A).val (axis F i) (axis F k) = 0 := by
  intro i k h
  simp [outer_at,h]

theorem cascade (e : ∀ z, C₀ z = (innerBlock α (A.plus (K.pull (rebase j v)))).C (A₀ z)) :
    ∀ z, single j v (outerBlock α (A.plus (K.pull (rebase j v)))) (C₀ z) =
      K.C (single j v A (A₀ z)) := by
  intro z
  rw [single,single,e,← Form.combine,partition_block,K.natural,Form.combine]

/-! A physical equality of maps determines every corrected equality span. At a positive branch one length suffices to recover all lengths. -/
theorem same_relation (a : Built r α π p s P₀ A₀) (b : Built r α π p s Q₀ C₀)
    (e : ∀ z, single j v H (C₀ z) = K.C (single j v A (A₀ z))) :
    Related Q₀ (transfer (installed P₀ p A j v) K.C T) (single j v H) := by
  intro w x
  constructor
  · rintro ⟨m,_,_,_,⟨z,y,c,rfl,_⟩,rfl,_⟩
    obtain ⟨X,h,g,t,rfl⟩ := (a.reads _ _ _).mp ⟨y,c⟩
    exact ⟨_,⟨m,(b.reads _ _ _).mpr ⟨X,h,g,t,rfl⟩⟩,e _⟩
  · rintro ⟨z,⟨m,y,c⟩,rfl⟩
    obtain ⟨X,h,g,t,rfl⟩ := (b.reads _ _ _).mp ⟨y,c⟩
    obtain ⟨y,v⟩ := (a.reads _ _ _).mpr ⟨X,h,g,t,rfl⟩
    exact ⟨m,_,_,_,⟨_,_,v,rfl,rfl⟩,(e _).symm,rfl⟩

theorem same_valid (a : Built r α π p s P₀ A₀) (b : Built r α π p s Q₀ C₀)
    (o : ∀ i, s i % 2 = 1) (d : 0 < l) (u : Allowed p s j v)
    (c : Legal p s H) (g : Legal (stretch p j l) s K)
    (m : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j α.zone))
    (e : ∀ z, single j v H (C₀ z) = K.C (single j v A (A₀ z))) :
    ∀ l' : ℤ, 0 < l' → Realizes (stretch p j l') s (installed Q₀ p H j v) (stars F j α.zone) := by
  have w := earlier_span o c u d b.good.sound (same_relation a b e) (m.corrected g.zero_slack)
  exact fun _ e => installed_valid o c u b.good.sound w e

/-! P.18.2. Nonrecursive contact masks specify what each stage leaves at its parent. Structural induction proves the corrected representation on every input. -/
set_option maxHeartbeats 1100000 in
theorem Built.clean (c : Built r α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : α.uniform s) (g : Legal p s (innerBlock α K)) : Cleaned r α π p s A₀ K := by
  induction c generalizing K with
  | void => exact clean_empty _ _ _ _ _
  | pair n v _ => exact clean_pair g o n v a
  | @merge α β _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [Structure.uniform] at a
    exact (ih o a.1 (inner_sub (α:=.merge α β) (fun _ _ h => Or.inl h) g)).merge
      (ik o a.2 (inner_sub (α:=.merge α β) (fun _ _ h => Or.inr h) g)) d
  | @raise α π p s P₀ A₀ l j v h A d pos u y leg off small range valid ih =>
    let B := innerBlock (.stretchBy l α) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((g.back pos.le).undo y)
    obtain ⟨Q,C₀,f,z⟩ := ih o a (inner_legal _ m)
    have w : ∀ i ∉ α.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ α.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have r₀ := same_valid d f.built o pos y (outer_legal _ m) g (valid _ pos) e
    refine ⟨_,_,.raise (h:=h) f pos u y (outer_legal _ m)
      (fun i v => outer_out (v₀ i v)) (out_zero _ _) small range r₀,e⟩
  | adjust _ z e ih =>
    obtain ⟨_,_,h,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.symm))
      (inner_fine g (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.symm⟩))
    exact ⟨_,_,.adjust h z e,f⟩

/-! Cleaned forest and root. Every exterior input has the same output before the final scalar projection, even while consumed singletons are still present. -/
structure Displayed (α : Structure I) (π p s : I → ℤ) (P₀ : FamilyOut F I) (A₀ : Op)
    (A : Form F V) : Prop where
  clean : Clean true α π p s P₀ A₀
  legal : Legal p s A
  cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0

theorem Built.display (c : Built true α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : α.uniform s) (m : Legal p s K) :
    ∃ Q C₀ H, Displayed α π p s Q C₀ H ∧ forestForm H C₀ = forestForm K A₀ ∧
      (∀ x, H.C (C₀ x) = K.C (A₀ x)) ∧ ∀ v : V, C₀ (gen F v) = A₀ (gen F v) := by
  obtain ⟨Q,C₀,h,v⟩ := c.clean o a (inner_legal α m)
  have e (x) : (outerBlock α K).C (C₀ x) = K.C (A₀ x) := by
    rw [v,← Form.combine,partition_block]
  refine ⟨Q,C₀,outerBlock α K,⟨h,outer_legal _ m,out_zero _ _⟩,?_,e,?_⟩
  · apply Contacts.vac_unique
    intro x
    rw [← forestForm_vac _ h.built.operator h.built.confined.one,
      ← forestForm_vac _ c.operator c.confined.one,e]
  · intro t
    have g : ∀ z : V, ∃ w : V, A₀ (gen F z) = gen F w := by
      clear o a m v e h
      induction c with
      | void | pair => exact fun z => ⟨z,rfl⟩
      | merge _ _ _ a b =>
        intro z
        obtain ⟨w,h⟩ := a z
        rw [LinearEquiv.trans_apply,h]
        exact b w
      | @raise α π p s P₀ A₀ l j v h A _ _ _ _ _ _ _ _ _ a =>
        intro z
        obtain ⟨w,d⟩ := a z
        rw [LinearEquiv.trans_apply,d]
        refine ⟨rebase j v w,?_⟩
        change push (rebase j v) (A.C (gen F w)) = _
        rw [A.atom,push_gen]
      | adjust _ _ _ a => exact a
    obtain ⟨w,hw⟩ := g t
    rw [v,hw,Form.atom]

/-! The exposed price sum is unchanged even with the singleton legs still present. The actual support is determined by the old response. -/
theorem Shifted.total (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (n : W.Nodup) (g : ∀ i ∈ W, i ∉ α.zone) (d : w+weight p W = 0) :
    ∑ i, twist W q i = ∑ i, p i := by
  have e : ∑ i, twist W q i = ∑ i, twist (X++W) p i := by
    apply c.step.total
    · intro i h
      have u : i ∉ W := fun k => g i k h
      exact ⟨by simp [twist,u],twist_old u⟩
    · intro i h
      simp [twist,show i ∉ X from fun m => h (c.step.belongs i m),c.zone i h]
  rw [e,total_twist _ (append_outside c.step.belongs c.step.nodup n g),
    BlockStep.append_cost,c.step.cost,d,mul_zero,sub_zero]

theorem Shifted.selected (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (n : Y.Nodup) (d : x = A₀ (term F Y.reverse)) : Z.Perm Y := by
  apply term_order (F:=F) c.link.nodup n
  apply A₀.injective
  have e := c.link.raw c.step
  rwa [inverse,from_empty (List.nodup_reverse.mpr c.link.nodup),d] at e

def Dictionary (α : Structure I) (π p s : I → ℤ) (M : Matrix I I F) :=
  ∃ P₀ A₀ A, Displayed α π p s P₀ A₀ A ∧ physical (forestForm A A₀) = M

end Spin

end NR53.Wedge
