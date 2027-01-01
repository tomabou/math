import FastLDMI.Brook.Map
import FastLDMI.Small.History

/-! # Physical histories retained by the large-node repair -/

open Matrix Finset LDMI
namespace FastLDMI.Brook
open Polar Arbor Small Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]

/-- The charged path of elementary physical reclosures at a single old node. -/
inductive Trail (P : Input V K) (C : Finset V) : Store V K → Store V K → ℤ → Prop
  | nil {x} : Trail P C x x 0
  | unit {x L α f g} (scene : Isle.Scene P C x L) (run : Grove.Code.Done P C x L α f g) :
      Trail P C x g.store 1
  | cat {x y z l u} (left : Trail P C x y l) (right : Trail P C y z u) :
      Trail P C x z (l+u)

/-- The recursive trace is proof data. The unmarked case keeps the old store
intact. Small nodes use the bounded local algorithm and large nodes expose each
one-unit change of the concatenated children's state. -/
inductive Audit (M : ℕ) (P Q : Input V K) (D : Finset V) :
    Finset V → V → (V → ℤ) → Matrix V V K → Twig V K → Store V K → Prop
  | skip {C h q L τ} : Audit M P Q D C h q L τ (tree h q τ)
  | small {C h q L τ w} (size : C.card ≤ M)
      (scope : Scope (Fintype.card V+1) (4*(C ∩ D).card) P Q C (C ∩ D) h q L τ)
      (time : Correct (Fintype.card V+1) (4*(C ∩ D).card) P Q C (C ∩ D) h q L τ w) :
      Audit M P Q D C h q L τ w.out
  | large {C : Finset V} {h q L l f} {x : Store V K} {B y S Z} (size : M < C.card) (hit : (C ∩ D).Nonempty)
      (old : Branch P (inside C) h q L l f x.toBed B)
      (family : Children (Fintype.card V+1) P Q C x B S Z)
      (kids : ∀ i ∈ sons C x.m, Audit M P Q D (part C x.m i) i x.q B (x.nodes i) (S i).out)
      (walk : Trail Q C (Small.start C x S) y l) :
      Audit M P Q D C h q L (.fork l f x.toBed x.nodes) y

end FastLDMI.Brook
