import NR53.PeelFactors
import NR53.PeelClosed
import NR53.PeelSlip

/-! A shear leaves the exterior word of any closed selection unchanged. When the pivot is present the added terms contain it twice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}
variable {R S : Four F}
variable {a₀ b₀ : I}

theorem prefixed (j : I) (v : I → F) (Z : List I) :
    basisElt F j * push (rebase j v) (term F Z) = basisElt F j * term F Z := by
  induction Z with
  | nil =>
    change _ * push _ 1 = _ * 1
    rw [map_one]
  | cons i Z ih =>
    change basisElt F j * push _ (basisElt F i * term F Z) =
      basisElt F j * (basisElt F i * term F Z)
    unfold basisElt at ih ⊢
    rw [map_mul,push_gen,rebase_axis,map_add,map_smul,← mul_assoc,mul_add,
      mul_smul_comm,gen_self,smul_zero,add_zero,gen_swap,neg_mul,mul_assoc,ih,
      ← mul_assoc,← neg_mul,← gen_swap,mul_assoc]

theorem word_fixed (h : v j = 1)
    (z : ∀ i ∈ Z, v i ≠ 0 → j ∈ Z) :
    push (rebase j v) (term F Z) = term F Z := by
  by_cases g : j ∈ Z
  · obtain ⟨c,e⟩ := term_perm (F:=F) (List.perm_cons_erase g)
    have r : rebase j v (axis F j) = axis F j := by
      rw [rebase_axis];simp [offset,h,axis]
    rw [e,map_smul]
    change c • push _ (gen F (axis F j) * term F (Z.erase j)) = _
    rw [map_mul,push_gen,r]
    exact congrArg (c • ·) (prefixed j v _)
  induction Z with
  | nil => exact map_one _
  | cons i Z ih =>
    have a : j ≠ i ∧ j ∉ Z := by simpa using g
    have q : v i = 0 := Classical.byContradiction (fun b => g (z _ (List.mem_cons_self ..) b))
    have u := ih (fun k m b => (g (z _ (List.mem_cons_of_mem i m) b)).elim) a.2
    change push _ (basisElt F i * term F Z) = basisElt F i * term F Z
    rw [map_mul,u,basisElt,push_gen,rebase_axis]
    simp [offset,axis,q,a.1]

/-! An entire tower on one pair has exactly the leaf output with the exposed price split. The ordering of the two legs is preserved. -/
theorem Ledger.strip_pair (g : Ledger xs α π p s P₀ A₀) (t : Tiny α.zone)
    (o : ∀ i, s i % 2 = 1) :
    ∃ β, Similar α β ∧
      Ledger (broad xs) β (posted xs π) p s P₀ (LinearEquiv.refl _ _) := by
  obtain ⟨i,j,v⟩ := t
  obtain ⟨a,b,n,u,y⟩ := g.one_leaf v
  have e : α.zone = {a,b} := u.zone.symm
  have l := (g.pair_all e).1
  have r := (g.increments l).1
  have z := only_two (show Tiny α.zone from ⟨a,b,e⟩) l
  have A : a ∈ α.zone := by rw [e];simp
  have B : b ∈ α.zone := by rw [e];simp
  have k : p b + p a = π b + π a := by
    have h := balanced_shift n (xs:=xs) (by rw [Set.pair_comm,← e];exact g.under)
    rw [r _ A,r _ B]
    omega
  have m : P₀ = leaf F p s a {a,b} := y.trans (leaf_eq (by
    intro c q h
    have d : c = b := (show c = a ∨ c = b from q).resolve_left h
    exact d.symm ▸ k.symm))
  rw [z.2,m]
  refine ⟨_,u,.pair n ?_ o⟩
  intro c w
  rw [posted,z.1,change_same l (e.symm ▸ w)]
  exact (r _ (e.symm ▸ w)).symm

/-! Factor the product of all two-axis towers out of a whole forest. Reordering is justified by commutation on disjoint subtrees. The exterior family output stays identical. -/
theorem Ledger.strip (g : Ledger xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1) :
    ∃ β B R, Similar α β ∧ Ledger (broad xs) β (posted xs π) p s P₀ B ∧
      PairProduct (twos xs) R ∧ A₀ = R.trans B := by
  induction g with
  | void => exact ⟨_,_,_,.refl,.void,.nil,rfl⟩
  | pair n g h =>
    rw [empty_post]
    exact ⟨_,_,_,.refl,.pair n g h,.nil,rfl⟩
  | @merge xs ys α β π p s P₀ P₁ A₀ A₁ a b d u w x y =>
    obtain ⟨α',B,R,e,l,t,rfl⟩ := x o
    obtain ⟨β',C,S,f,m,r,rfl⟩ := y o
    have h : Confined B α.zone := e.zone ▸ l.clean.built.confined
    have i := r.inside (L:=β.zone) (fun k v => b.under k (List.mem_filter.mp v).1)
    have q : (R.trans B).trans (S.trans C) = (R.trans S).trans (B.trans C) := by
      apply LinearEquiv.ext
      intro z
      simp only [LinearEquiv.trans_apply,h.commute d i.inside i.remote]
    simp only [broad,twos,List.filter_append]
    refine ⟨_,_,_,e.both f,?_,t.append r,q⟩
    refine .merge (.adjust l o ?_) (.adjust m o ?_) (by rw [e.zone,f.zone];exact d)
      (by rw [e.zone];exact u) (by rw [f.zone];exact w)
    · rw [e.zone]
      exact fun _ v => ⟨(posted_left b.under d v).symm,rfl,rfl⟩
    rw [f.zone]
    exact fun _ v => ⟨(posted_right a.under d v).symm,rfl,rfl⟩
  | @raise xs α π p s P₀ A₀ l j v h A a b c d e y q u r ih =>
    by_cases t : Tiny α.zone
    · have z := Ledger.raise (h:=h) a b c d e y q u r
      obtain ⟨β,s₀,b₀⟩ := z.strip_pair t o
      obtain ⟨i,k,m⟩ := t
      have h₀ := (only_two (L:=α.zone) (xs:=⟨α.zone,j,p j,l,v⟩::xs) ⟨i,k,m⟩
        (z.pair_all m).1).1
      rw [h₀]
      exact ⟨β,_,_,s₀,b₀,z.pairProduct ⟨i,k,m⟩,rfl⟩
    obtain ⟨β,B,R,f,m,r₀,rfl⟩ := ih o
    have g := Ledger.raise (A:=A) (h:=h) m b (f.zone.symm ▸ c) d e
      (by rw [f.zone];exact y) (fun i k b => q i k (f.cross b))
      (by rw [f.zone];exact u) (by rw [f.zone];exact r)
    rw [f.zone] at g
    unfold posted
    simp only [broad,twos,List.filter_cons,tiny,t,decide_false,Bool.not_false,
      Bool.false_eq_true,↓reduceIte]
    exact ⟨_,_,_,f.lift,g,r₀,rfl⟩
  | @adjust xs α π p s π' q t P₀ A₀ old odd eq ih =>
    obtain ⟨β,B,R,f,m,r,rfl⟩ := ih odd
    refine ⟨_,_,_,f,.adjust m odd ?_,r,rfl⟩
    rw [f.zone]
    intro i v
    exact ⟨by rw [posted,posted,(eq i v).1],(eq i v).2⟩

/-! Equality of the vacuum coefficient for each closed exchange word gives the exact same nonsingularity test, even when a restricted block is singular. -/
def Whole (xs : List (Slip F I)) (X : List I) :=
  ∀ a ∈ xs, ∀ i ∈ a.domain, i ∈ X → a.center ∈ X

theorem PairProduct.fixed (g : PairProduct xs A₀) (b : Whole xs Z) :
    A₀ (term F Z) = term F Z := by
  induction g with
  | nil => rfl
  | @step a xs A B e h i t u z ih =>
    rw [LinearEquiv.trans_apply,ih (fun b' v => b _ (List.mem_cons_of_mem _ v))]
    change push (rebase _ _) (A.C _) = _
    rw [empty_C z]
    apply word_fixed h
    intro j r v
    exact b a (List.mem_cons_self ..) j (Classical.byContradiction (fun l => v (u _ l))) r

theorem PairProduct.same_test (g : PairProduct xs B) (a : Whole xs Z)
    (n : Z.Nodup) (w : A₀ = B.trans A₁) (m : Spin A₀) (u : Spin A₁)
    (f : A₀ 1 = 1) (k : A₁ 1 = 1) :
    Regular (corner (physical (forestForm A A₀)) Z) ↔
      Regular (corner (physical (forestForm A A₁)) Z) := by
  have z : Whole xs Z.reverse := by
    intro c v i d t
    exact List.mem_reverse.mpr (a c v i d (List.mem_reverse.mp t))
  rw [← criterion n,← criterion n]
  simp only [rootFlip,LinearEquiv.trans_apply,pairing_apply,inverse,
    from_empty (List.nodup_reverse.mpr n)]
  rw [← forestForm_vac _ m f,← forestForm_vac _ u k,w,LinearEquiv.trans_apply,g.fixed z]

theorem Ledger.whole (g : Ledger xs α π p s P₀ A₀) (z : α.Closed Z)
    (b : ∀ i ∈ W, i ∉ α.zone) : Whole (twos xs) (Z ++ W) := by
  intro a v i d t
  have q := g.under a (List.mem_filter.mp v).1
  exact List.mem_append_left _ ((g.respects z a v i d _ q.1).mp
    ((List.mem_append.mp t).resolve_right (fun l => b i l (q.2 d))))

end Fold
end Spin

end NR53.Wedge
