import NR15.Root.Scanned

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag.M1
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Schur NR15.Run DNS DNS.Spine NR53.Front

variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype J] [DecidableEq J]
  {K : Matrix I I F} {h : I → I} {S T : Finset I}
  {f : I → F} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
  {L : List (Section I F)} {v : Seed F} {r : Mem F} {Y : Report F}

def Tint (χ : I → Bool) (p : I → ℤ) : Section I F → Prop
  | .first S i c => ∀ j ∈ S, c j ≠ 0 → χ j = χ i ∧ p j = p i
  | .second .. => True
def Toned (χ : I → Bool) (p : I → ℤ) (L : List (Section I F)) :=
  ∀ b ∈ L, Tint χ p b

def Selected (K : Matrix I I F) (h : I → I) (e : I → ℕ) (f : I → F)
    (χ : I → Bool) (p : I → ℤ) (y : Report F) :=
  ∃ L T, Reached K h univ f univ L T ∧ Print e L y.1 ∧
    Stack.Lists y.2 (T.image e) ∧ Toned χ p L

variable {s : Stars K h} {E : (hubs s f).Resolution}

theorem piece_tint
    (a : Graded K χ Bool.not) (c : Graded K p Neg.neg)
    (b : ∃ q, MonoRow χ q f) (d : ∃ q, MonoRow p q f)
    (k : Hub h) {i : I} (g : E.full k → E.row k i ≠ 0) :
    Tint χ p (piece E k i) := by
  obtain ⟨w,u⟩ := b
  obtain ⟨w',u'⟩ := d
  unfold piece
  split
  next t =>
    intro j _ v
    rw [Pi.smul_apply,smul_eq_mul] at v
    have r := (mul_ne_zero_iff.mp v).2
    exact ⟨E.one_grade a (fun b => Bool.not_not b) u t r (g t),
      E.one_grade c neg_neg u' t r (g t)⟩
  trivial

theorem tint_remap {E : J ≃ I} {b : Section J F}
    (v : Tint (χ ∘ E) (p ∘ E) b) : Tint χ p (remap E b) := by
  cases b with
  | first S i c =>
    intro j m r
    obtain ⟨k,n,rfl⟩ := mem_image.mp m
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at r
    exact v _ n r
  | second => trivial

theorem Align.selected {E : J ≃ I} {u : J → J}
    (a : Align E h u)
    (p₀ : Selected (K.submatrix E E) u (e ∘ E) (f ∘ E) (χ ∘ E) (p ∘ E) Y) :
    Selected K h e f χ p Y := by
  obtain ⟨L,T,x,y,z,q⟩ := p₀
  have v := a.reached x
  rw [image_every] at v
  refine ⟨_,_,v,⟨by rw [List.length_map]; exact y.1,?_⟩,by rw [image_image]; exact z,?_⟩
  · intro k m
    rw [List.getElem_map]
    exact remap_spells (y.2 k (by simpa using m))
  intro l m
  obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
  exact tint_remap (q _ r)

end NR15.Root.Flag.M1
