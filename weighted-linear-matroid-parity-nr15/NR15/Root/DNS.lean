import NR15.Root.Stars

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


open NR53.Skew Schur Matrix
variable {D : Finset T}

theorem nonsingular_out (u : Nonsingular (within T K) D) :
    Nonsingular K (castOut D) := by
  intro x v w
  have p := v.mono (sub_out D)
  apply p.cut_eq_zero
  apply u
  · exact fun i n => v _ (fun b => n ((mem_out i).mp b))
  intro i m
  change (block K T *ᵥ cut T x) i = 0
  rw [← p.block_mul K]
  exact w i ((mem_out i).mpr m)

theorem choice_out (p : AllOrNone h T) (a : ∀ i, h (h i) = h i)
    (u : Path.Choice (owner p a) id D) : Path.Choice h id (castOut D) := by
  intro i m
  obtain ⟨i,t,rfl⟩ := mem_image.mp m
  obtain ⟨j,w,z,b⟩ := u i t
  refine ⟨j.val,congrArg Subtype.val w,fun q => z (Subtype.ext q),?_⟩
  intro k q
  let l : T := ⟨k,p i i.property _ q⟩
  exact (mem_out l).trans ((b l (Subtype.ext q)).trans
    (or_congr Subtype.val_injective.eq_iff.symm Subtype.val_injective.eq_iff.symm))

theorem Stars.restrict (g : Stars K h) (p : AllOrNone h T) :
    Stars (within T K) (owner p g.idem) := by
  refine ⟨g.form.pull _,fun i => Subtype.ext (g.idem i),?_,
    fun i j t => g.inside _ _ (congrArg Subtype.val t),?_⟩
  · intro i
    obtain ⟨j,u,v⟩ := g.arms i.val
    exact ⟨⟨j,p i i.property _ u⟩,Subtype.ext u,fun t => v (congrArg Subtype.val t)⟩
  intro S q m r
  exact g.fresh _ (choice_out p g.idem q) (m.image _) (nonsingular_out r)

theorem Stars.promise (g : Stars K h) (a : ∀ i j, χ i = χ j → K i j = 0) :
    Promise K h χ :=
  ⟨g.idem,g.form.entry,a,fun _ p => (g.restrict p).split⟩

/-- The heavy-path construction.  The input table has a fixed address
for every physical axis, stable through all eliminations on this path.
The black count includes the black arms, and no bound on the white
count in terms of it is needed. -/
theorem ws : Bill F (Decompose (F:=F)) ∧
    ∀ {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {v : Seed F},
    Stored K h e χ v → Stars K h → (∀ i j, χ i = χ j → K i j = 0) →
    ∃ z, Decompose v z (wages (N I) (R χ)) ∧ Made K h e χ ∅ z :=
  ⟨pay_decompose,fun p g a => p.decompose (g.promise a)⟩

end NR15.Root.DNS.Spine

