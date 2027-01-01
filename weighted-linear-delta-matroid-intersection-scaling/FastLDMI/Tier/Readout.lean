import FastLDMI.Tier.Return

/-!
# Reading an ordinary layer from its exposed linear map
-/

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

def Readout (C : V → Prop) (x : Bed V K) (M : Polar.Change V K) (X : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    slide (x.B.submatrix e e) * Tier.block e M =
      screen ((zBlock M).submatrix e e) (X.submatrix e e)

omit [Fintype V] [Field K] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem z_sub (e : U → V) (M : Polar.Change V K) :
    zBlock (Tier.block e M) = (zBlock M).submatrix e e := rfl

omit [Fintype V] [DecidableEq V] in
theorem Sheet.iso (w : Sheet P C x M) (s : Span C e) : Iso (Tier.block e M) := by
  classical
  obtain ⟨k,b⟩ := w.heads s
  have a := Table.safe_join (fun i => (w.children s (b := k) b i).toSafe)
  rw [w.merge s] at a
  exact a.iso

omit [Fintype V] [DecidableEq V] [DecidableEq U] [Fintype U] in
theorem Sheet.local_raw (w : Sheet P C x M) (s : Span C e) :
    Local (x.m ∘ e) (Tier.block e M) := by
  intro i j n
  have k := w.block _ _ ((both_span s).mem i) ((both_span s).mem j) n
  simpa only [Function.comp_apply,spot] using k

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
theorem Local.z (a : Local g M) : LocalTo g (zBlock M) := fun {i j} n =>
  @a (inl i) (inl j) n

omit [Fintype V] [DecidableEq V] in
theorem Readout.unit (m : Readout C x M X) (w : Sheet P C x M) (s : Span C e) :
    IsUnit ((zBlock M).submatrix e e).det := by
  have t := (slide_iso (w.alt s)).mul (w.iso s)
  rw [m s] at t
  exact (screen_projects _ _).unit t

omit [Fintype I] in
theorem local_contact (h : Local g M) (u : IsUnit L.det)
    (b : ∀ i j, g i = g j → B i j = 0) (a : slide B * M = screen L X)
    (v : LocalTo g L) :
    B = exterior g L X := by
  have e : M * basis L⁻¹ = slide (-B + Table.inBasis L (-X)) := by
    have p := congrArg (fun Z => slide (-B) * Z * basis L⁻¹) a
    simp only [screen,basis_slide u,← Matrix.mul_assoc,slide_mul,neg_add_cancel,slide_zero,
      Matrix.one_mul] at p
    rw [p,Matrix.mul_assoc,basis_mul,mul_nonsing_inv _ u,basis_one,Matrix.mul_one]
    rfl
  have g₀ := h.mul (Local.basis v.inv)
  rw [e] at g₀
  ext i j
  rw [exterior,of_apply]
  split
  · exact b _ _ (by assumption)
  rename_i t
  have y : (-B + Table.inBasis L (-X)) i j = 0 := g₀.zero (i := inr i) (j := inl j) t
  rw [add_apply,neg_apply,neg_add_eq_zero] at y
  exact y

omit [Fintype V] in
theorem Readout.contact (m : Readout C x M X) (w : Sheet P C x M) (s : Span C e) :
    x.B.submatrix e e = exterior (x.m ∘ e) ((zBlock M).submatrix e e) (X.submatrix e e) := by
  refine local_contact (w.local_raw s) (m.unit w s) ?_ (m s) (w.local_raw s).z
  intro i j p
  by_contra n
  exact w.border _ _ (s.mem i) (s.mem j) n p

end
end FastLDMI.Tier
