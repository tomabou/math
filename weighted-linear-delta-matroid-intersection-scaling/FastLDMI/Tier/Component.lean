import FastLDMI.Tier.Readout

/-! # Restricting a recovered screen to its component and the next layer -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


variable {X R J₀ : Matrix V V K}

def Component (C : V → Prop) (M : Polar.Change V K) (X : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    block e M = screen ((zBlock M).submatrix e e) (X.submatrix e e)

theorem Readout.all (w : slide x.B * M = screen (zBlock M) X) : Readout All x M X := by
  intro U _ _ e s
  let b : U ≃ V := Equiv.ofBijective e ⟨s.inj,fun j => s.fill _ trivial⟩
  have h : Borderless (All ∘ slot) M := fun _ _ _ => Iff.rfl
  rw [← block_slide s,← block_right h s,w]
  exact Arbor.screen_reindex b _ _

omit [Fintype I] [DecidableEq I] in
theorem projected_component (l : Local g M) (s : Span (fun i => g i = g j) e)
    (a : IsUnit (zBlock M).det)
    (b : slide B * M = screen (zBlock M) X) (t : B.submatrix e e = 0) :
    block e M = screen ((zBlock M).submatrix e e) (X.submatrix e e) := by
  have v := congrArg (block e) b
  rw [block_right (l.outside (g j)) s,block_slide s,t,slide_zero,Matrix.one_mul,
    screen,block_left ((Local.basis l.z).outside (g j)) s,block_basis (l.z.border (g j)) s a,
    block_slide s] at v
  exact v

theorem Readout.component (w : Readout C x M X) (z : Sheet P C x M) (a : C i) :
    Component (region C x.m (x.m i)) M X := by
  classical
  let m := (Subtype.val : Subtype C → V)
  let p := Span.subtype C
  let j : Subtype C := ⟨i,a⟩
  intro U _ _ e s
  let b : U → Subtype C := fun i => ⟨e i,(s.mem i).1⟩
  have t : Span (fun u => (x.m ∘ m) u = (x.m ∘ m) j) b := by
    refine ⟨fun _ _ h => s.inj (congrArg Subtype.val h),fun k => (s.mem k).2,?_⟩
    intro k r
    obtain ⟨v,d⟩ := s.fill k.val ⟨k.property,r⟩
    exact ⟨v,Subtype.ext d⟩
  have k : (x.B.submatrix m m).submatrix b b = 0 := by
    ext i j
    by_contra n
    exact z.border _ _ (s.mem i).1 (s.mem j).1 n ((s.mem i).2.trans (s.mem j).2.symm)
  have l := projected_component (z.local_raw p) t (w.unit z p) (w p) k
  rw [block_block,z_sub,submatrix_submatrix,submatrix_submatrix] at l
  exact l

omit [Fintype V] [DecidableEq V] in
theorem Component.tile (a : Component C M X) (z : ∀ i, C i → P.offset i = 0) (s : Span C e)
    (q : V → ℤ) : P.tile e q M = (P.plain X).tile e q (zBlock M) := by
  simp only [Book.tile,Input.tile,Book.plain,a s,show ∀ i, P.offset (e i) = 0 from
    fun i => z _ (s.mem _),sum_const_zero,sub_zero]
  rfl

omit [Fintype V] in
theorem Branch.coordinates (w : Branch P C h q M l f x A) (m : Component C M X)
    (s : Span C e) (b : e k = h) :
    (zBlock M).submatrix e e = fan k (f ∘ e) * (zBlock A).submatrix e e ∧
      slide (x.B.submatrix e e) * block e A =
        screen ((zBlock A).submatrix e e) (X.submatrix e e) := by
  have n : (f ∘ e) k = 1 := by rw [Function.comp_apply,b,w.ready.1]
  have t := fan_unit n
  let F := fan k (f ∘ e)
  let L := (zBlock M).submatrix e e
  let Z := X.submatrix e e
  have v := w.map s k b
  rw [m s,fuse,Matrix.mul_assoc] at v
  have d : slide (x.B.submatrix e e) * block e A = screen (F⁻¹ * L) Z := by
    have c := congrArg (fun T => basis F⁻¹ * T) v
    simp only [screen,← Matrix.mul_assoc,basis_mul,
      show F⁻¹ * fan k (f ∘ e) = 1 from nonsing_inv_mul _ t,basis_one,Matrix.one_mul] at c
    exact c.symm
  have y : zBlock (slide (x.B.submatrix e e) * block e A) = (zBlock A).submatrix e e := by
    ext i j
    simp [zBlock,slide,Matrix.mul_apply,Fintype.sum_sum_type,one_apply]
    rfl
  rw [d,(screen_projects _ _).block] at y
  rw [← y]
  exact ⟨by dsimp [F,L]; rw [← Matrix.mul_assoc,mul_nonsing_inv _ t,Matrix.one_mul],d⟩

end
end FastLDMI.Tier
