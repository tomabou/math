import FastLDMI.Maintain.Unit

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

variable {A R : V → Prop} {v : Twig V K} {b : Bed V K}

/-- Physical data outside a local repair do not enter any of its tiles. -/
structure Same (A : V → Prop) (P Q : Input V K) : Prop where
  mate : ∀ i, A i → Q.mate i = P.mate i
  pay : ∀ i, A i → Q.pay i = P.pay i
  entry : ∀ i j, A i → A j → Q.mat i j = P.mat i j

namespace Same
variable (w : Same A P Q)
include w

theorem cut (r : ∀ i, R i → A i) : Same R P Q :=
  ⟨fun i z => w.mate _ (r _ z),fun i z => w.pay _ (r _ z),
   fun i j z k => w.entry i j (r _ z) (r _ k)⟩

theorem reverse : Same A Q P :=
  ⟨fun _ a => (w.mate _ a).symm,fun _ a => (w.pay _ a).symm,
    fun _ _ a b => (w.entry _ _ a b).symm⟩

theorem sub (s : Span A e) : Q.mat.submatrix e e = P.mat.submatrix e e :=
  Matrix.ext fun _ _ => w.entry _ _ (s.mem _) (s.mem _)

theorem tile (s : Span A e) (q : V → ℤ) (L : Matrix V V K) :
    Q.tile e q L = P.tile e q L := by
  have a : Q.paired e = P.paired e := by
    funext J; simp only [Input.paired,w.mate _ (s.mem _)]
  have b : Q.pay ∘ e = P.pay ∘ e := funext fun _ => w.pay _ (s.mem _)
  rw [Input.tile,Input.tile,a,b,w.sub s]

theorem face (a : Face P A h q L) : Face Q A h q L := by
  refine ⟨a.center,?_,?_,a.parity,?_,a.unit,?_⟩
  · intro i m; rw [w.mate _ m]; exact a.mate _ m
  · intro i m; rw [w.mate _ m]; exact a.isolated _ m
  · rw [w.mate _ a.center]; exact a.point
  intro U _ _ e s; rw [w.tile s]; exact a.good s

theorem surface (a : Surface P A b L) : Surface Q A b L := by
  refine ⟨a.fixed,fun i m => (w.cut fun _ p => p.1).face (a.faces i m),a.block,a.price,?_⟩
  intro U _ _ e s; rw [w.sub s]; exact a.contact s

theorem pair {J : Matrix V V K} (a : Pair P A h q L M J) : Pair Q A h q L M J := by
  refine ⟨?_,?_,?_,?_,?_,a.read,a.unit,?_,a.price⟩
  · rw [w.mate _ a.hub]; exact a.two
  · rw [w.mate _ a.hub]; exact a.ne
  · rw [w.mate _ a.hub,w.mate _ a.partner]; exact a.returnTo
  · rw [w.mate _ a.hub]; exact a.parity
  · rw [w.mate _ a.hub,w.pay _ a.hub,w.pay _ a.partner]; exact a.amount
  intro U _ _ e s; rw [w.sub s]; exact a.contact s

theorem branch (a : Branch P A h q L l f b M) : Branch Q A h q L l f b M := by
  refine ⟨w.surface a.low,a.positive,a.center,a.split,?_,a.parity,a.ready,a.prices,a.map,?_,?_⟩
  · intro i m; rw [w.mate _ m]; exact a.ordinary i m
  · intro U _ _ e s; rw [w.tile s]; exact a.base s
  intro U _ _ e s; rw [w.tile s]; exact a.top s

theorem real (a : Real P A h q L v) : Real Q A h q L v := by
  induction a with
  | point z => exact .point ⟨z.singleton,(w.mate _ z.member).trans z.fixed,z.read⟩
  | pair z => exact .pair (w.pair z)
  | fork z k ih =>
    exact .fork (w.branch z) fun i m => ih i m (w.cut fun _ p => p.1)

theorem forest (a : Forest P A x L) : Forest Q A x L :=
  ⟨w.surface a.toSurface,fun i m => (w.cut fun _ p => p.1).real (a.stored i m)⟩
end Same


end
end FastLDMI.Isle
