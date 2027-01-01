import FastLDMI.Arbor.Branch

/-! # Irrelevance of unreferenced fields in snapshots -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V U I K : Type} [Field K] [DecidableEq V]
  {P : Input V K} {C D : V → Prop} {h i j : V}
  {L M N R J : Matrix V V K} {q r : V → ℤ} {e : U → V} {t : Twig V K}
  {l : ℤ} {f : V → K} {x : Bed V K}

def Agrees (C : V → Prop) (q r : V → ℤ) (L M : Matrix V V K) : Prop :=
  (∀ i, C i → r i = q i) ∧ ∀ i j, C i → C j → M i j = L i j

namespace Agrees
variable (v : Agrees C q r L M) (s : Span C e)
include v s

omit [DecidableEq V] [Field K] in
theorem qeq : r ∘ e = q ∘ e := funext fun i => v.1 _ (s.mem i)

omit [DecidableEq V] [Field K] in
theorem matrix : M.submatrix e e = L.submatrix e e :=
  Matrix.ext fun i j => v.2 _ _ (s.mem i) (s.mem j)

omit [DecidableEq V] in
theorem tile [Fintype U] [DecidableEq U] (P : Input V K) :
    P.tile e r M = P.tile e q L := by rw [Input.tile,Input.tile,v.qeq s,v.matrix s]

end Agrees

theorem Pair.congr (a : Pair P C h q L R J) (v : Agrees C q r L M) : Pair P C h r M R J := by
  refine ⟨a.two,a.ne,a.returnTo,?_,?_,fun i j u n => ?_,?_,?_,?_⟩
  · rw [v.1 _ a.hub,v.1 _ a.partner]; exact a.parity
  · rw [v.1 _ a.hub,v.1 _ a.partner]; exact a.amount
  · rw [v.2 i j u n,a.read i j u n]
  · intro U _ _ e s; rw [v.matrix s]; exact a.unit s
  · intro U _ _ e s; rw [v.matrix s]; exact a.contact s
  intro i j u n t
  rw [v.1 _ u,v.1 _ n]; exact a.price _ _ u n t

theorem Branch.congr (a : Branch P C h q L l f x N) (v : Agrees C q r L M) :
    Branch P C h r M l f x N := by
  refine ⟨a.low,a.positive,a.center,a.split,a.ordinary,a.parity,a.ready,
    fun i p => (v.1 i p).trans (a.prices i p),?_,?_,?_⟩
  · intro U _ _ e s k b; rw [v.matrix s]; exact a.map s k b
  · intro U _ _ e s
    rw [show P.tile e x.q M = P.tile e x.q L from
      Agrees.tile (q := x.q) (r := x.q) ⟨fun _ _ => rfl,v.2⟩ s P]
    exact a.base s
  intro U _ _ e s k b; rw [v.tile s]; exact a.top s k b

theorem Real.congr (a : Real P C h q L t) (w : D = C) (v : Agrees C q r L M) :
    Real P D h r M t := by
  subst D
  cases a with
  | point u => exact .point ⟨u.singleton,u.fixed,(v.2 h h u.member u.member).trans u.read⟩
  | pair u => exact .pair (u.congr v)
  | fork u k => exact .fork (u.congr v) k

end
end FastLDMI.Arbor
