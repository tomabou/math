import NR53.MergeFee

/-! Restoring internal contacts and pulling all the external
contacts back through a change of coordinates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z v : I → F}
  {x y : Ext F (I → F)}

structure SplitForm (a : I → G) (A B : Form F (I → F)) where
  localForm : Form F (I → F)
  lift : (I → F) →ₗ[F] (I → F)
  separate : ∀ i j, a i ≠ a j → localForm.val (axis F i) (axis F j) = 0
  total : ∀ i j, localForm.val (axis F i) (axis F j) +
    B.val (lift (axis F i)) (lift (axis F j)) = A.val (axis F i) (axis F j)

namespace SplitForm
variable (q : SplitForm a A B)

def adj (q : SplitForm a A B) (c : I → F) : I → F :=
  fun i => c ⬝ᵥ q.lift (axis F i)

def send (q : SplitForm a A B) (x : Ext F (I → F)) :=
  push q.lift (q.localForm.C x)

omit [Fintype I] in
theorem separates : Separates a q.send := by
  constructor
  · simp [send,Form.one]
  · intro k x y h j
    unfold send
    rw [h.factor j,map_mul]
    intro i u r w
    exact q.separate _ _ (fun e => w (e.symm.trans u))

theorem dual (c : I → F) :
    (dotProductEquiv F I c).comp q.lift = dotProductEquiv F I (q.adj c) := by
  apply (Pi.basisFun F I).ext
  intro i
  rw [Pi.basisFun_apply]
  change c ⬝ᵥ q.lift (axis F i) = q.adj c ⬝ᵥ axis F i
  rw [dot_axis]
  rfl

theorem test (c z : I → F) (m : OnAxes Set.univ x) :
    tested B c z (q.send x) = tested A (q.adj c) (q.adj z) x := by
  have e : (q.localForm.plus (B.pull q.lift)).C x = A.C x :=
    m.form_eq (fun i _ j _ => q.total i j)
  rw [tested_eq,tested_eq,send,Form.natural,← Form.combine,e,cut_push,cut_push,q.dual,q.dual,
    vac_push]

variable {P : H → FamilyOut F I} {Q : G → FamilyOut F I} {f : H → G}

theorem fees [Finite G] (c z : I → F)
    (r : ∀ k, Located (P k) {i | a i = f k}) (d : Central P)
    (h : ∀ k, Related (grouped P f k) (Q k) q.send) :
    Costs (Join Q Set.univ) B c z = Costs (Join P Set.univ) A (q.adj c) (q.adj z) := by
  have m : ∀ k, Located (grouped P f k) {i | a i = k} := by
    intro k w b x y u
    exact Join.place u (fun l j _ _ _ _ v => (r l v).more (fun _ t => Eq.trans t j))
  have e := (q.separates.joins m h Set.univ).group d
  have t {w b x y} (u : Join P Set.univ w b x y) :=
    q.test c z (u.place (fun k _ _ _ _ _ v => (r k v).more (Set.subset_univ _)))
  funext w; apply propext
  constructor
  · rintro ⟨_,x,_,u,n⟩
    obtain ⟨l,⟨b,y,j⟩,rfl⟩ := (e w x).mp ⟨_,_,u⟩
    exact ⟨b,l,y,j,by rwa [← t j]⟩
  · rintro ⟨_,x,_,u,n⟩
    obtain ⟨b,y,j⟩ := (e w (q.send x)).mpr ⟨_,⟨_,_,u⟩,rfl⟩
    exact ⟨b,_,y,j,by rwa [t u]⟩

end SplitForm
end NR53.Wedge
