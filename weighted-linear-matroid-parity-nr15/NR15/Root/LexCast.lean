import NR15.Root.LexNormal

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


open DNS.Spine DNS
variable {ρ ι : I → ℕ} {c : I → F} {D E : Finset T}
    {o : AllOrNone h T} {a₀ : ∀ i, h (h i) = h i} {κ : ↥T → ℕ}

theorem extend_order (m : StarOrder (owner o a₀) κ) :
    ∃ ι, StarOrder h ι ∧ ∀ i : T, ι i.val = κ i := by
  obtain ⟨e,d⟩ := initialOrder h
  let n := univ.sup κ
  let f := fun i => if u : i ∈ T then κ ⟨i,u⟩ else n+1+e i
  have t (i) (u : i ∈ T) : f i = κ ⟨i,u⟩ := dif_pos u
  have p (i : T) : κ i ≤ n := Finset.le_sup (f:=κ) (mem_univ i)
  refine ⟨f,?_,fun i => t _ i.property⟩
  intro i j
  by_cases v : i ∈ T
  · rw [t _ v]
    by_cases w : j ∈ T
    · rw [t _ w,m]
      exact ⟨fun u => congrArg Subtype.val u,fun u => Subtype.ext u⟩
    rw [show f j = _ from dif_neg w]
    exact iff_of_false (by have := p ⟨i,v⟩; omega) (fun u => w (o _ v _ u.symm))
  rw [show f i = _ from dif_neg v]
  by_cases w : j ∈ T
  · rw [t _ w]
    exact iff_of_false (by have := p ⟨j,w⟩; omega) (fun u => v (o _ w _ u))
  rw [show f j = _ from dif_neg w,add_right_inj,d]

theorem cast_higher (o : AllOrNone h T) (a₀ : ∀ i, h (h i) = h i)
    (e : ∀ i : T, ι i.val = κ i)
    (p : Higher h ρ ι (castOut D) (castOut E)) :
    Higher (owner o a₀) (here T ρ) κ D E := by
  intro i m
  rcases p _ ((mem_out _).mpr m) with y|⟨j,n,w⟩
  · exact .inl ((mem_out _).mp y)
  obtain ⟨j,l,rfl⟩ := mem_image.mp n
  refine .inr ⟨j,l,?_⟩
  rcases w with v|v
  · exact .inl ⟨Subtype.ext v.1,v.2⟩
  exact .inr ⟨fun z => v.1 ((mem_out _).mpr z),by rw [← e,← e]; exact v.2⟩

theorem LexNormal.cast {A : Sequence T F} (s : Stars K h)
    (b : LexNormal (within T K) (owner o s.idem) D (cut T c) (here T ρ) A) :
    LexNormal K h (castOut D) c ρ (A.map liftNote) := by
  obtain ⟨κ,m⟩ := b
  obtain ⟨ι,t,u⟩ := extend_order m.order
  have q : Normal (within T K) (owner o s.idem) D (cut T c) (here T ρ) A := m.ordered
  refine ⟨ι,t,q.cast s,?_⟩
  intro P v M a
  obtain ⟨B,D',y,rfl,w⟩ := List.map_eq_append_iff.mp a
  cases D' with
  | nil => simp at w
  | cons z N =>
    simp only [List.map_cons,List.cons.injEq] at w
    obtain ⟨rfl,rfl⟩ := w
    intro g p n V o' r
    have d := cast_image (r.hit.1.1.trans (sub_out _))
    have e (V : Finset T) :
        Won (Realizes (within T K) (owner o s.idem) D (cut T c)) (cut T g) V ↔
        Won (Realizes K h (castOut D) c) g (castOut V) := by
      rw [won_iff (s.restrict o),cast_live,cast_hit,won_iff s]
    rw [← d] at r o' ⊢
    exact congrArg castOut (m.forward _ _ _ y _ (lost_lift p)
      (mt ((cast_dot ..).trans ·) n) _ (cast_higher o s.idem u o') ((e _).mpr r))

end NR15.Root.Flag
