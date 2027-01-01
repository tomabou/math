import LDMI.Board
import LDMI.Attach
import LDMI.Input

/-! Closed list of representation changes. Each record has the same
stored fields as the corresponding product, in the same order.
The region tag is represented by an optional index. -/
namespace LDMI
inductive Tag : Type → Type → Type 1 where
  | frame {V : Type} : Tag ((V → V) × Finset V × Finset V × Finset V) (Frame V)
  | dual {V W : Type} : Tag (Finset V × (V → Finset V) × (V → W) × (V → W)) (Dual V W)
  | state {V K W : Type} : Tag (Finset V × Finset V × Dual V W × Mat V K) (State V K W)
  | problem {V K W : Type} : Tag (Frame V × Mat V K × (V → W)) (Problem V K W)
  | menu {V : Type} : Tag (Finset V × (V → V → Bool) × (V → Finset V)) (Menu V)
  | wood {V : Type} : Tag ((V → Menu V) × Finset V × Finset V × Finset V × (V → V) × (V → V) × (V → V) × Finset V × (V → V → Bool)) (Wood V)
  | extension {V : Type} : Tag (Finset V × V × Bool × V × V × Menu V × (V → V → Bool)) (Extension V)
  | wide {V K W : Type} : Tag (Mat V K × (V → W) × (V → V)) (Wide V K W)
  | input {E X Y K W : Type} : Tag (Mat (E ⊕ X) K × Finset (E ⊕ X) × Mat (E ⊕ Y) K × Finset (E ⊕ Y) × (E → W)) (Input E X Y K W)
  | site {V : Type} : Tag (Option V) (Site V)

namespace Tag
variable {A B : Type}

def pack (t : Tag A B) : A → B :=
  match t with
  | .frame => fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  | .dual => fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  | .state => fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
  | .problem => fun x => ⟨x.1,x.2.1,x.2.2⟩
  | .menu => fun x => ⟨x.1,x.2.1,x.2.2⟩
  | .wood => fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2⟩
  | .extension => fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩
  | .wide => fun x => ⟨x.1,x.2.1,x.2.2⟩
  | .input => fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  | .site => fun x => x.elim .all Site.inner

def unpack (t : Tag A B) : B → A :=
  match t with
  | .frame => fun x => (x.mate,x.real,x.req,x.bank)
  | .dual => fun x => (x.cuts,x.inside,x.q,x.a)
  | .state => fun x => (x.F,x.S,x.d,x.A)
  | .problem => fun x => (x.f,x.M,x.c)
  | .menu => fun x => (x.keys,x.lt,x.path)
  | .wood => fun x => (x.guide,x.roots,x.seen,x.rev,x.par,x.ent,x.own,x.active,x.lt)
  | .extension => fun x => (x.lost,x.bud,x.rev,x.parent,x.entry,x.menu,x.lt)
  | .wide => fun x => (x.A,x.a,x.m)
  | .input => fun x => (x.left,x.tl,x.right,x.tr,x.w)
  | .site => fun x => match x with | .all => none | .inner i => some i

@[simp] theorem unpack_pack (t : Tag A B) (x : A) : t.unpack (t.pack x) = x := by
  cases t <;> first | rfl | cases x <;> rfl
@[simp] theorem pack_unpack (t : Tag A B) (x : B) : t.pack (t.unpack x) = x := by
  cases t <;> first | rfl | cases x <;> rfl

end Tag
end LDMI
