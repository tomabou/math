import FastLDMI.Arms.Fibers
set_option maxHeartbeats 700000

/-! # Ordinary-pair representation of a physical panel of arms -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Polar.Layout
open FastLDMI.Arms Bundle

variable {T I G K L : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Field K] [Fintype L]
    {J : G → Type} (U : Layout T I G K)

def columns {b : L → G} (C : Panel U.heads b K) :
    Matrix (Axes T L) (Labels T I) K :=
  Arms.attach Sum.inl C.pair

def base {b : L → G} (C : Panel U.heads b K) : Matrix (Axes T L) (Axes T L) K :=
  gram (U.columns C) (tight U.q U.B)

structure Exhibits (F : U.Ordered J) (a : Ranking G L J) (C : Panel U.heads a.group K) :
    Prop where
  levels : ∀ i v, (F i).level v = a.height i v
  blank : ∀ i, ((F i).arm (a.blank i)).vec = Star.unitVec K (U.heads i)
  active : ∀ x v, a.key (a.group x) v = some x →
    ((F (a.group x)).arm v).vec (U.heads (a.group x)) = 0 ∧
    C.column x = ((F (a.group x)).arm v).vec
  unused : ∀ x, ¬a.live x → C.column x = 0

variable {U} {S : Chart T I K} {t : Finset T} {A : Allowed U.group}
    {F : U.Ordered J} {a : Ranking G L J} {C : Panel U.heads a.group K}
    {d : Finset L} {j : ∀ i, J i}

namespace Exhibits
variable (r : U.Exhibits F a C)
include r

omit [Fintype G] [Fintype L] in
theorem ready (e : a.Encoded d j) : C.Ready (a.toTrack.top d) (F.virtual j) := by
  refine ⟨fun x m y n z => ((e x).mp m).unique ((e y).mp n) z,
    fun x m => r.active _ _ ((e x).mp m),?_⟩
  intro i k
  have z : j i = a.blank i := by
    apply a.distinct
    rw [a.zero]
    cases u : a.key i (j i) with
    | none => rfl
    | some x =>
      exact (k x ((e x).mpr (Ranking.chosen u)) (a.local_key _ _ _ u)).elim
  exact (congrArg (fun l => ((F i).arm l).vec) z).trans (r.blank i)

variable (model : U.Models S)
include model

theorem compiles (m : t ⊆ S.live) :
    Implements a t F (U.gate t) (U.base C) := by
  classical
  have alt : Alt (U.base C) := gram_alt _ (tight_alt model.contact U.q)
  refine ⟨alt,?_,r.levels,?_,?_⟩
  · intro x y z v
    change loneV _ (a.group x) (Star.unitVec K (U.heads (a.group x))) ⬝ᵥ _ =
      loneV _ (a.group y) (Star.unitVec K (U.heads (a.group y))) ⬝ᵥ _
    rw [z]
  · intro d ok x n
    by_contra bad
    obtain ⟨y,_,w,_⟩ := ok.edge_minor alt (show Track.endpt x ∈ axes t d by
      simp [Track.endpt,n])
    apply w
    change loneV _ _ (C.column x) ⬝ᵥ _ = 0
    rw [dot_lone,r.unused _ bad,zero_dotProduct]
  · intro d j _ e
    have isol : Port.Isolated Sum.inl t (Port.hub U.heads) :=
      ⟨model.isolated.inj.mono m,fun i k => model.isolated.fix i (m k),
        fun i k => model.isolated.only i (m k)⟩
    have test := (r.ready e).conormal.addTerminals
      ((r.ready e).apart_terminals isol) Sum.inl_injective
    rw [gate,accepts,outer,Matrix.mul_assoc]
    exact (test.close _).symm

theorem layered (exactness : U.represent S A F)
    (nonempty : ∀ i v, (F i).support v = ∅ → (F i).level v = 0) :
    U.Layered S A F a (U.base C) :=
  ⟨model,exactness,fun _ => r.compiles model,nonempty⟩

end Exhibits
end FastLDMI.Polar.Layout
