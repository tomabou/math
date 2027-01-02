import NR15.Root.Cascade

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


structure End (Q : Finset I) (c p : I → F) : Prop where
  on : On Q p
  norm : c ⬝ᵥ p = 1

theorem End.correction (u : End Q c p) (a : On Q y) :
    y - (c ⬝ᵥ y) • p ∈ slice Q c := by
  refine ⟨a.sub (fun i m => by simp [u.on _ m]),?_⟩
  rw [dotProduct_sub,dotProduct_smul,u.norm,smul_eq_mul,mul_one,sub_self]

theorem End.rule (u : End Q c p) (a : Blind [] f g (slice Q c))
    (b : x ∈ slice Q c) (d : On Q y) :
    det f g x y = (c ⬝ᵥ y)*det f g x p := by
  have t := miss_nil.mp (a _ b _ (u.correction d))
  rw [← eval,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero,eval,eval] at t
  exact t

theorem hit_independent (u : Flat K S) (v : Hit K S f g)
    (a : Rad K S x) (n : x ≠ 0) :
    ∃ y, Rad K S y ∧ det f g x y ≠ 0 := by
  obtain ⟨c,d⟩ := nz_dot n
  obtain ⟨y,b,t,w⟩ := u c
  refine ⟨y,b,fun e => ?_⟩
  obtain ⟨r,rfl⟩ := v.parallel a b n e
  rw [dotProduct_smul,smul_eq_mul] at t
  exact w (by rw [(mul_eq_zero.mp t).resolve_right d,zero_smul])

theorem End.test (u : End Q c p) (a : Blind [] f g (slice Q c))
    (r : S ⊆ Q) (l : Flat K S) :
    Hit K S f g ↔ ∃ x, Ray K S c x ∧ det f g x p ≠ 0 := by
  constructor
  · intro t
    have d (x) (m : Rad K S x) (b : c ⬝ᵥ x = 0) (n : x ≠ 0) :
        det f g x p ≠ 0 := by
      obtain ⟨y,e,v⟩ := hit_independent l t m n
      rw [u.rule a ⟨m.1.mono r,b⟩ (e.1.mono r)] at v
      exact (mul_ne_zero_iff.mp v).2
    obtain ⟨x,m,b,n⟩ := l c
    exact ⟨x,Ray.of_det m b d n,d _ m b n⟩
  rintro ⟨x,m,z⟩ y e b d
  have q : det f g x y = 0 := by rw [det,b,d,mul_zero,mul_zero,sub_zero]
  rw [u.rule a ⟨m.rad.1.mono r,m.orth⟩ (e.1.mono r)] at q
  obtain ⟨t,k⟩ := m.gen _ e ((mul_eq_zero.mp q).resolve_right z)
  have w : det f g y p = 0 := by rw [det,b,d,zero_mul,zero_mul,sub_zero]
  rw [flip,← eval,k,dotProduct_smul,smul_eq_mul,eval,flip] at w
  by_contra n
  have j : t ≠ 0 := fun d => n (by rw [k,d,zero_smul])
  exact (neg_ne_zero.mpr (mul_ne_zero j (neg_ne_zero.mpr z))) w

theorem End.through {W : Set (I → F)} (u : End Q c p) (t : Seen L f y)
    (a : ∀ x ∈ W, Miss L f g x y) (b : ∀ v ∈ D, v.1 ∈ W)
    (s : slice Q c ⊆ W) (r : S ⊆ Q) (l : Flat K S) (m : M.Sublist (L++D)) :
    Hit K S (visit M f g).1 (visit M f g).2 ↔
    ∃ x, Ray K S c x ∧ probe M f g x p ≠ 0 :=
  u.test (fun _ i _ j => miss_nil.mpr (((blind t a).extend b) _ (s i) _ (s j) _ m)) r l

end NR15.Root.Flag
