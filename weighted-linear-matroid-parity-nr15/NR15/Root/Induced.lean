import NR15.Root.Down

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


def here (T : Finset I) (f : I → H) (i : T) := f i.val
def within (T : Finset I) (K : Matrix I I F) := K.submatrix
  (fun i : T => i.val) (fun i : T => i.val)
def owner (p : AllOrNone h T) (y : ∀ i, h (h i) = h i) (i : T) : T :=
  ⟨h i.val,p i i.property _ (y i)⟩
def link (T : Finset I) (δ : I → Finset I) (i : T) :=
  univ.filter (fun j : T => j.val ∈ δ i.val)
def castOut (S : Finset T) := S.image (fun i : T => i.val)

variable {p : AllOrNone h T} {y : ∀ i, h (h i) = h i}
  {D : Finset T}

@[simp] theorem mem_out (i : T) : i.val ∈ castOut D ↔ i ∈ D :=
  by simp [castOut]

theorem sub_out (D : Finset T) : castOut D ⊆ T := by
  intro i m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  exact j.property

@[simp] theorem cast_full (T : Finset I) : castOut (univ : Finset T) = T := by
  refine Subset.antisymm (sub_out _) ?_
  exact fun i m => (mem_out ⟨i,m⟩).mpr (mem_univ _)

@[simp] theorem cast_compl (D : Finset T) : castOut Dᶜ = T \ castOut D := by
  ext i
  by_cases m : i ∈ T
  · exact (mem_out (D:=Dᶜ) ⟨i,m⟩).trans ((mem_compl).trans ((not_congr
      (mem_out (D:=D) ⟨i,m⟩)).symm.trans (by simp [m])))
  exact iff_of_false (fun q => m (sub_out _ q)) (fun q => m (mem_sdiff.mp q).1)

@[simp] theorem cast_card (D : Finset T) : (castOut D).card = D.card :=
  card_image_of_injective _ Subtype.val_injective

theorem cast_sum {M : Type} [AddCommMonoid M] (D : Finset T) (f : I → M) :
    ∑ i ∈ castOut D, f i = ∑ i ∈ D, f i.val :=
  sum_image (Subtype.val_injective.injOn)

theorem image_cast (D : Finset T) : D.image (here T e) = (castOut D).image e :=
  by rw [castOut,image_image]; rfl

theorem here_names (T : Finset I) : names (here T e) = T.image e :=
  by rw [names,image_cast,cast_full]

theorem cast_all (g : AllOrNone (owner p y) D) :
    AllOrNone h (castOut D) := by
  intro i m j q
  obtain ⟨i,m1,rfl⟩ := mem_image.mp m
  let j' : T := ⟨j,p i i.property _ q⟩
  exact mem_image_of_mem _ (g i m1 j' (Subtype.ext q))

theorem cast_link (p : AllOrNone h T) (s : Links h δ) (i : T) :
    castOut (link T δ i) = δ i.val := by
  ext j
  constructor
  · intro u
    obtain ⟨v,m,rfl⟩ := mem_image.mp u
    exact (mem_filter.mp m).2
  intro u
  exact (mem_out (D:=link T δ i)
    ⟨j,p i i.property j (s.localize _ _ u)⟩).mpr (mem_filter.mpr ⟨mem_univ _,u⟩)

theorem linked (p : AllOrNone h T) (y : ∀ i, h (h i) = h i)
    (s : Links h δ) : Links (owner p y) (link T δ) := by
  refine ⟨fun i j m => Subtype.ext (s.localize _ _ (mem_filter.mp m).2),?_⟩
  intro D v i m j q
  have f : AllOrNone h (castOut D) := by
    apply s.complete
    intro r n
    obtain ⟨r,n1,rfl⟩ := mem_image.mp n
    rw [← cast_link p s r]
    exact image_mono _ (v r n1)
  exact (mem_out j).mp (f i ((mem_out i).mpr m) j (congrArg Subtype.val q))

end NR15.Root.DNS.Spine

