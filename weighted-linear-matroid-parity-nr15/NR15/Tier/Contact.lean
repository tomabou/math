import NR15.Tier.Groups
import NR15.Tier.LocalRead

/-! Coordinate realization of a local trial: the exposed matrix is
the pullback of the equality contacts to the realized child basis. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Builder Finset Matrix Module
variable {F I C H W : Type} [Field F] [DecidableEq I]
  {x : Builder.Input F}
  {o : Fin (count x) → H} {leg : Y x → B x ⊕ W}
  {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {A : Form F (I → F)} {d : Dual F (I → F)}
  {stem : H → I} {v : Fin (count x) → I → F}
  {w : B x ⊕ W → I → F}

def test (A : Form F (I → F)) (d : Dual F (I → F)) :=
  (response d).comp A.C

def responseOn {o : C → H} (A : Form F (I → F)) (d : Dual F (I → F))
    (u : C → Channel F I) : Choice o → I → F :=
  test A d ∘ product u

structure Coordinates (A : Form F (I → F)) (d : Dual F (I → F))
    (o : Fin (count x) → H) (stem : H → I) (v : Fin (count x) → I → F)
    (leg : Y x → B x ⊕ W) (w : B x ⊕ W → I → F)
    (K : Matrix (B x) W F) (f : B x ⊕ W → F) : Prop extends Groups o leg where
  base : ∀ i, w (leg (i,false)) = axis F (stem (o i))
  vector : ∀ i, w (leg (i,true)) = v i
  form : A.table w = bipartite K
  input : ∀ i, d (w i) = f i

namespace Coordinates
variable (c : Coordinates A d o stem v leg w K f)
include c

theorem word_eq [Fintype W] [DecidableEq W] (l : List (Fin (count x))) :
    Wedge.push (extend w) (term F (axesList leg l)) = (l.map (letter o stem v)).prod := by
  induction l with
  | nil => simp [term,axesList,Wedge.word]
  | cons i l ih =>
    rw [axesList,term,Wedge.word,Wedge.word,map_mul,map_mul,push_gen,push_gen,
      extend_axis,extend_axis,c.base,c.vector,List.map_cons,List.prod_cons,← mul_assoc]
    rw [show Wedge.push (extend w) (Wedge.word F (axis F) (axesList leg l)) = _ from ih]
    rfl

theorem pull_eq [Fintype W] [DecidableEq W] :
    A.pull (extend w) = matrixForm (bipartite_alt K) := by
  apply Form.val_inj
  apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
  rw [A.row,c.form]
  rfl

theorem input_eq [Fintype W] [DecidableEq W] :
    d.comp (extend w) = dotProductEquiv F _ f := by
  apply (Pi.basisFun F _).ext
  intro i
  rw [Pi.basisFun_apply]
  change d (extend w (axis F i)) = f ⬝ᵥ axis F i
  rw [extend_axis,c.input,dot_axis]

theorem reading [Fintype W] [DecidableEq W] (a : Choice o) :
    responseOn A d (letter o stem v) a = extend w (answer K f leg (c.encode a)) := by
  change response d (A.C (a.val.toList.map (letter o stem v)).prod) = _
  rw [← c.word_eq,A.natural,c.pull_eq,read_push,c.input_eq]
  rfl

theorem weights {r : Fin (count x) → ℤ} (price : ∀ i, scores x i.val = r i)
    (a : Choice o) : amount r a = valueOf leg (c.encode a) :=
  sum_congr rfl (fun i _ => (price i).symm)

theorem tiers [Fintype W] [DecidableEq W] {D : Type} {labels : D → Labels x}
    {r : Fin (count x) → ℤ} (price : ∀ i, scores x i.val = r i)
    (inj : Function.Injective (extend (F := F) w)) (mono : Ordinary.MonoTrial (white x) f)
    (h : Tiers F (wanted K f leg) (score x) labels) :
    Tiers F (responseOn A d (letter o stem v)) (amount r)
      (c.decode ∘ chooseTicket h) := by
  have q := (ticket_tiers h mono).push (extend w) inj
  apply q.replace c.encode _ (fun _ => rfl) _ (c.weights price)
  intro a
  exact ⟨1,one_ne_zero,by rw [one_smul,c.reading];rfl⟩

end Coordinates
end NR15.Tier.Tree
