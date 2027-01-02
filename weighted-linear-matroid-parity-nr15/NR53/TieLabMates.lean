import NR53.TieLabEntry

/-! Local sign sums separate over disjoint top parts, including the signed contribution of a whole stretched tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.ByOwner
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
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
open scoped Classical

def localSign (α : Structure I) (s : I → ℤ) (i : I) :=
  fun j => if α.together i j then s j else 0

def SmallChange (α : Structure I) (s : I → ℤ) (Z : List I) :=
  ∀ i, -2 ≤ weight (localSign α s i) Z

theorem elsewhere (e : i ∉ α.zone) :
    weight (localSign α s i) Z = 0 := by
  have d (j) : ¬α.together i j := fun t => e (Structure.member t).1
  induction Z with
  | nil => rfl
  | cons j xs ih => rw [weight_cons,ih,localSign,ite_eq_right (d j),zero_add]

theorem share_merge (d : Disjoint α.zone β.zone) (u : Pick α X) (v : Pick β Y)
    (a : SmallChange α s X) (b : SmallChange β s Y) :
    SmallChange (.merge α β) s (X++Y) := by
  intro i
  have h : weight (localSign (.merge α β) s i) X = weight (localSign α s i) X := by
    apply Rule.reweight
    intro j e
    have t : ¬β.together i j := fun z =>
      Set.disjoint_left.mp d (u.belongs _ e) (Structure.member z).2
    simp [localSign,Structure.together,t]
  have k : weight (localSign (.merge α β) s i) Y = weight (localSign β s i) Y := by
    apply Rule.reweight
    intro j e
    have t : ¬α.together i j := fun z =>
      Set.disjoint_left.mp d (Structure.member z).2 (v.belongs _ e)
    simp [localSign,Structure.together,t]
  rw [BlockStep.append_cost,h,k]
  by_cases g : i ∈ α.zone
  · rw [elsewhere (Set.disjoint_left.mp d g : i ∉ β.zone),add_zero]
    exact a i
  rw [elsewhere g,zero_add]
  exact b i

theorem share_high (e : Pick α X) (h : -2 ≤ weight s X) :
    SmallChange (.stretchBy l α) s X := by
  intro i
  by_cases g : i ∈ α.zone
  · have t : weight (localSign (.stretchBy l α) s i) X = weight s X := by
      apply Rule.reweight
      intro j t
      exact ite_eq_left (show (Structure.stretchBy l α).together i j from ⟨g,e.belongs j t⟩)
    rwa [t]
  rw [elsewhere (show i ∉ (Structure.stretchBy l α).zone from g)]
  decide

theorem share_change (e : Pick α X) (u : ∀ i ∈ α.zone, s i = t i)
    (a : SmallChange α s X) : SmallChange α t X := by
  intro i
  apply (a i).trans_eq
  apply Rule.reweight
  intro j v
  simp only [localSign,u j (e.belongs j v)]

/-! A nonzero equality coefficient exposes at most two axes per root, so at most two more column axes than rows can change there. -/
theorem boundary_bound (r : Realizes (stretch p j l) s P₀ (stars F j L))
    (e : j ∈ L) (g : ∀ i ∈ L, -1 ≤ s i) (a : P₀ w b x y) (m : y ≠ 0) :
    -2 ≤ b := by
  have h : y ∈ Submodule.span F (stars F j L) := by
    rw [← r.span]
    exact Submodule.subset_span (show y ∈ tightSet P₀ from ⟨_,_,_,a⟩)
  obtain ⟨Y,k,hk,u,z⟩ := choose_boundary h e m
  have v := (prices_at (r.bound a).1 hk z).2.1
  rw [← v]
  cases hk with
  | keep => change (-2:ℤ) ≤ 0; decide
  | move k _ =>
    simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := g j e
    have := g k u
    omega

set_option maxHeartbeats 1200000 in
theorem read_change (c : Built r α π p s P₀ A₀) (g : ∀ i ∈ α.zone, -1 ≤ s i)
    (m : Pick α Z) :
    ∃ y, P₀ (weight π Z) (weight s Z) (A₀ (term F Z.reverse)) y ∧
      (y ≠ 0 → SmallChange α s Z) := by
  induction c generalizing Z with
  | void =>
    cases m
    exact ⟨1,⟨rfl,rfl,rfl,rfl⟩,fun _ _ => by change (-2:ℤ) ≤ 0; decide⟩
  | @pair i j π p s n d o =>
    obtain ⟨y,t⟩ := (read_pair (F:=F) (s:=s) n d _ _ _).mpr ⟨Z,m,rfl,rfl,rfl⟩
    refine ⟨y,t,fun _ k => ?_⟩
    cases m with
    | empty => change (-2:ℤ) ≤ 0; decide
    | full =>
      have a := g i (by simp [Structure.zone])
      have b := g j (by simp [Structure.zone])
      simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,localSign]
      split_ifs <;> omega
  | @merge α β π p s P₀ P₁ A₀ A₁ f h d ih ik =>
    cases m with
    | @both _ _ X Y u v =>
      obtain ⟨y,m,a⟩ := ih (fun i t => g i (.inl t)) u
      obtain ⟨z,n,b⟩ := ik (fun i t => g i (.inr t)) v
      refine ⟨y*z,⟨_,_,_,_,_,_,_,_,m,n,BlockStep.append_cost _ _ _,BlockStep.append_cost _ _ _,
        read_merge f.confined h.confined d u v,rfl⟩,fun t => share_merge d u v (a ?_) (b ?_)⟩
      · intro e; exact t (by rw [e,zero_mul])
      · intro e; exact t (by rw [e,mul_zero])
  | @raise α π p s P₀ A₀ l j v h A c pos held allow leg off small range all _ =>
    cases m with
    | high u =>
      obtain ⟨z,t⟩ := (c.reads _ _ _).mpr ⟨Z,u,rfl,rfl,rfl⟩
      have y : installed P₀ p A j v (weight π Z) (weight s Z)
          ((A₀.trans (liftAt A j v h)) (term F Z.reverse)) (peak p A j v z) :=
        ⟨_,_,t,rfl,rfl⟩
      exact ⟨_,y,fun t => share_high u (boundary_bound (all _ pos) held g y t)⟩
  | @adjust α π p s π' q t _ _ _ _ d ih =>
    obtain ⟨y,k,h⟩ := ih (fun i e => (d i e).2.2.symm ▸ g i e) m
    rw [Rule.reweight Z π π' (fun i e => (d i (m.belongs _ e)).1),
      Rule.reweight Z s t (fun i e => (d i (m.belongs _ e)).2.2)] at k
    exact ⟨y,k,fun z => share_change m (fun i e => (d i e).2.2) (h z)⟩

/-! The regular physical minor and its exact zero slack give the owner bound for the particular tight change. -/
theorem allowed (c : Built r α π p s P₀ A₀) (g : ∀ i, -1 ≤ s i) (leg : Legal p s A)
    (m : α.Closed Z) (n : Z.Nodup) (v : ∀ i ∈ Z, i ∈ α.zone)
    (b : W.Nodup) (j : ∀ i ∈ W, i ∉ α.zone) (k : weight π Z + weight p W = 0)
    (d : Regular (corner (physical (forestForm A A₀)) (Z++W))) :
    SmallChange α s Z := by
  obtain ⟨X,h,u⟩ := c.ordered m n v
  have l := regular_reorder (K:=forestForm A A₀) d (append_outside v n b j)
    (u.symm.append_right W)
  have e := assembled_regular c (c.distinct h) b j h.belongs l
  obtain ⟨y,f,r⟩ := read_change c (fun i _ => g i) h
  rw [← reorder_cost u π] at k
  have nz := (root_tight (c.good.sound.bound f).1 leg k e).1
  intro i
  exact (r nz i).trans_eq (reorder_cost u _)

/-! Every changed physical leg has a companion in precisely the same top part. -/
theorem mate (c : Built r α π p s P₀ A₀) (v : α.Closed Z)
    (h : i ∈ α.zone) (z : i ∈ Z) :
    ∃ j, j ∈ α.zone ∧ j ∈ Z ∧ i ≠ j ∧ ∀ k, α.together k i ↔ α.together k j := by
  induction c with
  | void => exact False.elim h
  | @pair i₁ j _ _ _ n _ _ =>
    rw [Structure.Closed] at v
    rw [Structure.zone,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact ⟨i₁,.inr rfl,v.mp z,n.symm,fun _ => by simp [Structure.together]⟩
    · exact ⟨j,.inl rfl,v.mpr z,n,fun _ => by simp [Structure.together]⟩
  | @merge α β _ _ _ _ _ _ _ _ _ d ih ik =>
    rcases (show i ∈ α.zone ∨ i ∈ β.zone from h) with hi|hi
    · obtain ⟨j,hj,a,b,t⟩ := ih v.1 hi
      refine ⟨j,.inl hj,a,b,fun k => ?_⟩
      have u : ¬β.together k i := fun e => Set.disjoint_left.mp d hi (Structure.member e).2
      have w : ¬β.together k j := fun e => Set.disjoint_left.mp d hj (Structure.member e).2
      simp only [Structure.together,u,w,or_false,t]
    obtain ⟨j,hj,a,b,t⟩ := ik v.2 hi
    refine ⟨j,.inr hj,a,b,fun k => ?_⟩
    have u : ¬α.together k i := fun e => Set.disjoint_left.mp d (Structure.member e).2 hi
    have w : ¬α.together k j := fun e => Set.disjoint_left.mp d (Structure.member e).2 hj
    simp only [Structure.together,u,w,false_or,t]
  | raise _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨j,hj,a,b,_⟩ := ih v h
    exact ⟨_,hj,a,b,fun _ => ⟨fun t => ⟨t.1,hj⟩,fun t => ⟨t.1,h⟩⟩⟩
  | adjust _ _ _ ih => exact ih v h

end NR53.Wedge.Spin.ByOwner
