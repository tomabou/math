import FastLDMI.Arms.Restore.Stage

/-! # Recover a normal direction from the selected kernel -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


theorem Used.line (p : Used h B X s) (k : Clean h B X.zone)
    (y' : flat B s X.normal y) : ∃ c : K, y = c • echo B s X.normal := by
  obtain ⟨r,u⟩ := p.test
  have b := p.packet.broken k
  exact (tested u).line (b.flat _) (fun z => ((b.signal _ _).mp u)
    (by rw [z,dotProduct_zero])) y'

theorem Used.pole (p : Used h B X s) (k : Clean h B X.zone) :
    ∃ x, Null B s x ∧ X.normal ⬝ᵥ x ≠ 0 := by
  obtain ⟨r,u⟩ := p.test
  have b := p.packet.broken k
  exact b.detect (fun _ => p.line k) (b.flat _) (fun z => ((b.signal _ _).mp u)
    (by rw [z,dotProduct_zero]))

theorem Used.rest (p : Used h B X s) (k : Clean h B X.zone)
    (n : Supp (X.zone \ D) r) (e : f ⬝ᵥ r = 0) :
    Rest X D s f r := by
  obtain ⟨x,q,a⟩ := p.pole k
  let c := (X.normal ⬝ᵥ r) / (X.normal ⬝ᵥ x)
  refine ⟨n,e,r - c • x,⟨fun i h => ?_,?_⟩,fun i h => ?_⟩
  · have z := q.1 _ (show i ∉ s from fun j => h (p.packet.sub j))
    simp [(n.mono sdiff_subset) _ h,z]
  · rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ a,sub_self]
  simp [q.1 _ h]

theorem Rest.zero (p : Supp (X.zone \ D) r) (e : X.normal ⬝ᵥ r = 0) :
    Rest X D ∅ 0 r :=
  ⟨p,zero_dotProduct _,r,⟨p.mono sdiff_subset,e⟩,fun _ _ => by simp⟩

omit [Fintype V] in
theorem away_of_sub
    (p : Supp (s \ D) r) : Away D r :=
  fun _ m => p _ (fun y => (mem_sdiff.mp y).2 m)

theorem Stage.shift (p : Stage h B D J X s f) (o : Projection B C D J)
    (m : Projected B C D r y) (v : Rest X D s f r) (n : X.inside x)
    (b : Supp s (x-r)) : Supp D (y-x) ∧ Clear B J (y-x) := by
  have a := supp_sub m.change (b.mono p.sub)
  rw [sub_sub_sub_cancel_right] at a
  refine ⟨a,(o.clear m).sub (p.clear n ?_)⟩
  have q := zero_dot b p.away
  rw [dotProduct_comm,dotProduct_sub,v.quiet,sub_zero] at q
  exact q

omit [DecidableEq V] in
theorem ratio_zero (k : Alt B) (a : Supp s x) (n : Null B s y)
    (m : f ⬝ᵥ y ≠ 0) {c : K}
    (z : ∀ i ∈ s, (B *ᵥ x) i = c * f i) : c = 0 := by
  have v : y ⬝ᵥ B *ᵥ x = 0 := by rw [Star.alternate k,zero_dot (y := B *ᵥ y) a n.2,neg_zero]
  rw [support_dot n.1 (w := c • f) z,dotProduct_comm,smul_dotProduct,smul_eq_mul] at v
  exact (mul_eq_zero.mp v).resolve_right m

end FastLDMI.Arms.Restore

/-! # A projected row orthogonal to the selected columns has only
one extra degree of freedom in a used block -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


theorem Stage.along (p : Stage h B D J X s f)
    (m : Supp D z) (n : Clear B J z)
    (u : Used h B X s) (e : f = wire B X s)
    {a : K} (y : ∀ i ∈ s, (B *ᵥ z) i = a * X.normal i) :
    ∃ c, ∀ i ∈ X.zone, (B *ᵥ z) i = a * X.normal i + c * f i := by
  obtain ⟨v,g,k,r⟩ := p.separate _ m n
  let b := (B *ᵥ (z-v)) X.pivot
  have h (i) (l : i ∈ X.zone) :
      (B *ᵥ z) i - (B *ᵥ v) i = b * X.normal i := by
    rw [← Pi.sub_apply,← mulVec_sub]
    exact r i l
  obtain ⟨x,q,t⟩ := u.pole p.clean
  have d : a-b = 0 := by
    apply ratio_zero p.clean.alt g q t
    intro i l
    have w := h i (p.in_zone l)
    rw [y _ l] at w
    rw [sub_mul];linear_combination -w
  have eq := sub_eq_zero.mp d
  have w : flat B s X.normal v := by
    refine ⟨⟨g,fun i l => ?_⟩,k⟩
    have j := h i (p.in_zone l)
    rw [y _ l,eq] at j
    exact sub_eq_self.mp j
  obtain ⟨c,rfl⟩ := u.line p.clean w
  refine ⟨c,fun i l => ?_⟩
  have j := h i l
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,← eq] at j
  rw [e,wire]
  exact sub_eq_iff_eq_add.mp j

theorem Stage.silent (p : Stage h B D J X s f)
    (m : Supp D z) (n : Clear B J z)
    {a : K} (y : ∀ i ∈ s, (B *ᵥ z) i = a * X.normal i)
    (k : X.inside x) (w : f ⬝ᵥ x = 0) :
    x ⬝ᵥ B *ᵥ z = 0 := by
  rcases p.phase with ⟨t,_⟩|⟨u,e⟩
  · obtain ⟨v,g,_,r⟩ := p.separate _ m n
    have l : v = 0 := funext (fun i => g _ (by rw [t];simp))
    rw [l,sub_zero] at r
    rw [dotProduct_comm];exact r.silent k
  obtain ⟨c,h⟩ := p.along m n u e y
  rw [support_dot k.1 (w := a • X.normal + c • f) h,dotProduct_comm,
    add_dotProduct,smul_dotProduct,smul_dotProduct,k.2,w,smul_zero,smul_zero,add_zero]

theorem Projected.dot (p : Projected B C D x y) (v : Away D r) :
    r ⬝ᵥ B *ᵥ y = r ⬝ᵥ C *ᵥ x := by
  apply support_dot (s := univ \ D)
  · exact fun _ h => v _ (by simpa using h)
  exact fun _ h => p.result _ (mem_sdiff.mp h).2

end FastLDMI.Arms.Restore

/-! # Orthogonality at different used blocks and at unused blocks -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


theorem Stage.weight (p : Stage h B D J X s f) (v : Rest X D s f r)
    (b : Supp s (x-r)) : f ⬝ᵥ x = 0 := by
  have q := zero_dot b p.away
  rw [dotProduct_comm,dotProduct_sub,v.quiet,sub_zero] at q
  exact q

theorem Stage.pull (p : Stage h B D J X s f)
    (k : Rest X D s f r) (u : X.inside x) (w : Supp s (x-r))
    (a : Projected B C D y z) (b : Supp D (z-g)) (n : Clear B J (z-g))
    {c : K} (m : ∀ i ∈ s, (B *ᵥ g) i = c * X.normal i) :
    r ⬝ᵥ C *ᵥ y = x ⬝ᵥ B *ᵥ g := by
  have e : ∀ i ∈ s, (B *ᵥ (z-g)) i = -c * X.normal i := by
    intro i t
    rw [mulVec_sub,Pi.sub_apply,a.killed i (p.sub t),m _ t,zero_sub,neg_mul]
  have d := p.silent b n e u (p.weight k w)
  rw [mulVec_sub,dotProduct_sub] at d
  have j := zero_dot (w.mono p.sub) a.killed
  rw [sub_dotProduct] at j
  rw [← a.dot (away_of_sub k.side),← sub_eq_zero.mp j,sub_eq_zero.mp d]

theorem Stage.orth (p : Stage h B D J X s f) (q : Stage h B D J Y t g)
    (o : Projection B C D J) (a : Y.orth X B)
    (i : Rest X D s f x) (j : Rest Y D t g y) : x ⬝ᵥ C *ᵥ y = 0 := by
  obtain ⟨u,b,k⟩ := i.lift
  obtain ⟨v,n,l⟩ := j.lift
  obtain ⟨z,r⟩ := o.project y (away_of_sub j.side)
  obtain ⟨d,h⟩ := q.shift o r j n l
  have e := a _ n
  rw [p.pull i b k r d h (fun j m => e _ (p.in_zone m)),dotProduct_comm]
  exact e.silent b

theorem Stage.preserve (p : Stage h B D J X ∅ 0)
    (o : Projection B C D J) (u : X.inside x) (v : X.inside y) :
    x ⬝ᵥ C *ᵥ y = x ⬝ᵥ B *ᵥ y := by
  have sub : X.zone ⊆ X.zone \ D := by
    intro i z
    refine mem_sdiff.mpr ⟨z,fun m => ?_⟩
    exact notMem_empty i (p.overlap.symm ▸ mem_inter.mpr ⟨z,m⟩)
  have j := Rest.zero (v.1.mono sub) v.2
  have i := Rest.zero (u.1.mono sub) u.2
  obtain ⟨z,r⟩ := o.project y (away_of_sub j.side)
  obtain ⟨d,h⟩ := p.shift o r j v (fun _ _ => by simp)
  exact p.pull i u (fun _ _ => by simp) r d h (c := 0) (by simp)

end FastLDMI.Arms.Restore
