import NR15.Root.BridgeReady

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS
variable {D E : Finset T} {u v w₀ : ↥T → F} {o : AllOrNone h T}
  {a₀ : ∀ i, h (h i) = h i}

def castIn (T S : Finset I) := (univ : Finset ↥T).filter (fun i => i.val ∈ S)

@[simp] theorem mem_in (i : T) : i ∈ castIn T S ↔ i.val ∈ S := by simp [castIn]

theorem cast_image (a : S ⊆ T) : castOut (castIn T S) = S := by
  ext i
  constructor
  · intro u
    obtain ⟨v,m,rfl⟩ := mem_image.mp u
    exact (mem_in _).mp m
  exact fun t => (mem_out ⟨i,a t⟩).mpr ((mem_in _).mpr t)

theorem cast_inj : castOut D = castOut E → D = E := by
  intro e
  ext i
  rw [← mem_out,← mem_out (D:=E),e]

theorem cast_dot (f : I → F) (u : ↥T → F) :
    f ⬝ᵥ extend T u = cut T f ⬝ᵥ u := by
  rw [dot_cut (extend_on T u),cut_extend]

theorem cast_on (a : On D u) : On (castOut D) (extend T u) := by
  intro i n
  by_cases m : i ∈ T
  · rw [extend,dite_eq_left m]
    exact a _ (mt (mem_out _).mpr n)
  exact extend_on T u i m

theorem cast_cut (a : On (castOut D) x) : On D (cut T x) :=
  fun _ g => a _ (mt (mem_out _).mp g)

theorem cast_rad (u : Rad K (castOut D) x) : Rad (within T K) D (cut T x) := by
  refine ⟨cast_cut u.1,fun i m => ?_⟩
  change (Schur.block K T *ᵥ cut T x) i = 0
  rw [← (u.1.mono (sub_out _)).block_mul]
  exact u.2 _ ((mem_out i).mpr m)

theorem extend_rad (t : Rad (within T K) D u) : Rad K (castOut D) (extend T u) := by
  refine ⟨cast_on t.1,?_⟩
  intro i m
  obtain ⟨i,q,rfl⟩ := mem_image.mp m
  change K i.val ⬝ᵥ extend T u = 0
  rw [cast_dot]
  exact t.2 _ q

theorem cast_nonzero (b : u ≠ 0) : extend T u ≠ 0 :=
  fun e => b (by rw [← cut_extend T u,e]; rfl)

theorem cast_hit : Hit (within T K) D (cut T f) (cut T g) ↔ Hit K (castOut D) f g := by
  constructor
  · intro a x t p q
    have m := t.1.mono (sub_out _)
    rw [dot_cut m] at p q
    exact m.cut_eq_zero (a _ (cast_rad t) p q)
  intro a u m p q
  by_contra k
  exact cast_nonzero k (a _ (extend_rad m) (by rwa [cast_dot]) (by rwa [cast_dot]))

theorem choice_in (o : AllOrNone h T) (a₀ : ∀ i, h (h i) = h i)
    (p : Path.Choice h id (castOut D)) :
    Path.Choice (owner o a₀) id D := by
  intro i m
  obtain ⟨j,y,t,v⟩ := p i.val ((mem_out _).mpr m)
  refine ⟨⟨j,o _ i.property _ y⟩,Subtype.ext y,fun b => t (congrArg Subtype.val b),?_⟩
  intro k w
  rw [← mem_out,v _ (congrArg Subtype.val w)]
  exact or_congr ⟨fun b => Subtype.ext b,congrArg Subtype.val⟩ ⟨fun b => Subtype.ext b,congrArg Subtype.val⟩

theorem cast_live : Live (owner o a₀) D E ↔ Live h (castOut D) (castOut E) := by
  refine ⟨fun v => ⟨image_mono _ v.1,choice_out o a₀ v.2.1,v.2.2.image _⟩,?_⟩
  intro v
  exact ⟨fun i n => (mem_out i).mp (v.1 ((mem_out i).mpr n)),choice_in o a₀ v.2.1,
    by obtain ⟨_,q⟩ := v.2.2; obtain ⟨j,m,_⟩ := mem_image.mp q; exact ⟨j,m⟩⟩

theorem cast_weak (o : AllOrNone h T) (a₀ : ∀ i, h (h i) = h i)
    (p : Weak h ρ (castOut D) (castOut E)) :
    Weak (owner o a₀) (here T ρ) D E := by
  intro i m
  rcases p _ ((mem_out _).mpr m) with y|⟨j,n,w,u⟩
  · exact .inl ((mem_out _).mp y)
  obtain ⟨j,l,rfl⟩ := mem_image.mp n
  exact .inr ⟨j,l,Subtype.ext w,u⟩

end NR15.Root.Flag
