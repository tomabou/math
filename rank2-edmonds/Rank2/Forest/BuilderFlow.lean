import Rank2.Forest.BuilderKit
import Rank2.Forest.DetectPins

/-! Normalized pivot extension as a fragment with a dependent row
type. The output labels describe only the newly added pivots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Elim Code Run Matrix

variable {I J U K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype U]
    {A : Wire} {g : Gauge K} {x : A K} {n w H s G h r b : ℕ}
    {Y : Matrix I J K} {M : Matrix U J K}
    {y : Bank A I J} {a : Bank A U J} {p : Builder I J U}
    {e : I → J} {q : Thin.Choice J}

abbrev Extended (I J : Type) (q : Thin.Choice J) := Mat (I ⊕ Fin q.1) J

structure Enlarged [DecidableEq I] (g : Gauge K) (b : ℕ) (e : I → J)
    (Y : Matrix I J K) (M : Matrix U J K) (q : Thin.Choice J)
    (V : Matrix (I ⊕ Fin q.1) J K) : Prop where
  bound : q.1 ≤ Fintype.card U
  normal : Reduced (Sum.elim e q.2) V
  source : Source g b V
  kept : Spans V Y
  incoming : Spans V M
  modified : V.submatrix Sum.inl id = Y - Y.submatrix id q.2 * V.submatrix Sum.inr id

namespace Builder

variable [DecidableEq J] [DecidableEq U]

def insert (p : Builder I J U) (e : I → J) (y : Bank A I J) (a : Bank A U J) :
    Flow A (Extended I J) :=
  .keep (first p e y a) ((Thin.parse p.solve .snd).bind fun q =>
    .send q (build p q.2 y))

theorem inserted [DecidableEq I] (e : I → J) (hp : Ready p n w H s G)
    (hy : Delivers g y x Y 4 h) (ha : Delivers g a x M 4 h)
    (hr : Reduced e Y) (hs : Source g b Y) (hm : Small g b M) :
    Arrives g (insert p e y a) x (fun q V => Enlarged g b e Y M q (Matrix.of V))
      (99*w) (extendH n H s G h) := by
  let Z := clear e Y M
  let t := firstH n H h
  have he := first_expr e hp hy ha
  have hd : Expr g (Code.snd (A := A) (B := Mat U J)) (x,Z) Z 0 t :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,he.2⟩
  have ht : h ≤ t := by unfold t firstH; omega
  have hu : Fintype.card J * Fintype.card U ≤ w := (Nat.mul_comm ..).le.trans hp.ui
  unfold insert
  refine (Arrives.keep he.1 ((Thin.parsed hp.solve hd).bind
      (v := 60*w) (b := buildH n H t) ?_)).weaken
    (by unfold Thin.inspectW; omega) (by dsimp only [extendH,Thin.inspectH,t]; omega)
  rintro ⟨r,q⟩ _ ⟨P,f,hf,rfl⟩
  have hb := build_expr hp (hy.weaken le_rfl ht) he.2 hf
  refine Arrives.send hb.1 ?_
  exact ⟨by simpa using Fintype.card_le_of_embedding f,
    grow_normal hr hf,grow_source hs hm hf,append_top,fresh hf,rfl⟩

end Builder
end Rank2.Forest.Space
