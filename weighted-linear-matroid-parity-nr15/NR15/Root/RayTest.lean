import NR15.Root.EvenChoice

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


theorem Ray.line (u : Ray K S f x) (l : Flat K S) (a : Alt K) :
    Path.Line (Schur.block K S) (cut S f) (cut S x) := by
  have r := u.rad.1
  refine ⟨fun h => u.ne (r.cut_eq_zero (cons_eq_zero.mp h).2),?_,?_⟩
  · rw [action,← dot_cut r,u.orth,u.rad.block,zero_smul,sub_zero,cons_zero]
  intro z m
  obtain ⟨b,v,rfl⟩ := split z
  rw [action,cons_eq_zero,sub_eq_zero] at m
  obtain ⟨y,t,d⟩ := u.witness l
  have q := (show Alt (Schur.block K S) from a.pull _).annihilate t.block v
  rw [m.2,dotProduct_smul,dotProduct_comm,← dot_cut t.1,smul_eq_mul] at q
  have p := (mul_eq_zero.mp q).resolve_right d
  obtain ⟨j,s⟩ := u.gen (extend S v)
    (Rad.of_block (extend_on S v) (by rw [cut_extend,m.2,p,zero_smul]))
    (by rw [dot_cut (extend_on S v),cut_extend,m.1])
  have e := congrArg (cut S) s
  rw [cut_extend] at e
  refine ⟨j,?_⟩
  ext (_|i)
  · simp [p]
  exact congrFun e i

theorem hit_iff (l : Flat K S) (a : Alt K) :
    Hit K S f g ↔ Test (Schur.block K S) (cut S f) (cut S g) r := by
  constructor
  · intro u
    obtain ⟨x,v,m⟩ := u.ray l
    exact ((v.line l a).test (a.pull _)).mpr (by rwa [← dot_cut v.rad.1])
  intro u x w m d
  apply w.1.cut_eq_zero
  apply (cons_eq_zero.mp (cons_eq_zero.mp (u
    (cons 0 (cons 0 (cut S x))) ?_)).2).2
  exact kernel_eq.mpr (by
    rw [← dot_cut w.1,← dot_cut w.1,w.block,m,d]
    simp)

theorem Rad.add (u : Rad K S x) (v : Rad K S y) : Rad K S (x+y) :=
  ⟨u.1.add v.1,fun i m => by simp [mulVec_add,u.2 _ m,v.2 _ m]⟩

theorem Rad.eq_of_scale (u : Rad K S x) (v : Rad K S y) (t : Hit K S f g)
    (p : f ⬝ᵥ x = f ⬝ᵥ y) (q : g ⬝ᵥ x = g ⬝ᵥ y) : x = y :=
  sub_eq_zero.mp (t _ (u.sub v) (by rw [dotProduct_sub,p,sub_self])
    (by rw [dotProduct_sub,q,sub_self]))

end NR15.Root.Flag
