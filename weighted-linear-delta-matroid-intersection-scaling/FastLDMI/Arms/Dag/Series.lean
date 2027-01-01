import FastLDMI.Arms.Dag.Potential

/-! # A sequence of probes in decreasing priority order -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}
    {T U : List (I × I)} {S Z : List (Script I K)}

inductive Series (M : I → Symbol I K) (A : Finset I) :
    Finset I → (I → I) → List (I × I) → Finset I → (I → I) → List (Script I K) → Prop
  | nil {L φ} : Series M A L φ [] L φ []
  | cons {L φ i j R ξ P T J ψ S} : Probe M A L φ i j R ξ P →
      Series M A R ξ T J ψ S → Series M A L φ ((i,j) :: T) J ψ (P :: S)

def entries (S : List (Script I K)) := (S.map Script.count).sum
def nodes (S : List (Script I K)) := (S.map Script.size).sum

def Refuted (M : I → Symbol I K) (ρ : I → K) (L : Finset I) (d : I × I) :=
  ∀ t ⊆ L, ¬Two (view M ρ) t (view M ρ d.1) (view M ρ d.2)

def Running (M : I → Symbol I K) (ρ : I → K) (L : Finset I) :
    List (I × I) → List (Script I K) → Prop
  | [],[] => True
  | (i,j) :: T,P :: S => Sharp M L (M i) (M j) ρ P ∧
      (P.Silent ρ → Refuted M ρ L (i,j) ∧ Running M ρ L T S)
  | _,_ => False

theorem Running.restore (o : Ordered (view M ρ)) (d : Fade (view M ρ) L J)
    (v : Running M ρ J T S) : Running M ρ L T S := by
  induction T generalizing S with
  | nil => cases S <;> simp_all [Running]
  | cons i T ih =>
    cases S with
    | nil => exact v
    | cons P S =>
      refine ⟨v.1.restore o d,fun e => ⟨?_,ih (v.2 e).2⟩⟩
      intro t n y
      exact (v.2 e).1 _ (y.live o d n) y

namespace Series

theorem terminates (p : Paint (view M 0) A L φ) (q : Fade (view M 0) univ L)
    (T : List (I × I)) : ∃ J ψ S, Series M A L φ T J ψ S := by
  induction T generalizing L φ with
  | nil => exact ⟨_,_,_,.nil⟩
  | cons i T ih =>
    obtain ⟨J,ψ,P,v⟩ := probe_terminates p i.1 i.2
    obtain ⟨r,s,_⟩ := (v.report p q).fail P.silent_zero
    obtain ⟨_,_,_,z⟩ := ih s (q.trans r)
    exact ⟨_,_,_,.cons v z⟩

theorem correct (v : Series M A L φ T J ψ S)
    (p : Paint (view M ρ) A L φ) (q : Fade (view M ρ) univ L) :
    Running M ρ L T S := by
  induction v with
  | nil => trivial
  | cons a _ ih =>
    have y := a.report p q
    refine ⟨y.best,fun e => ?_⟩
    obtain ⟨r,l,g⟩ := y.fail e
    exact ⟨g,(ih l (q.trans r)).restore p.upper r⟩

theorem count (v : Series M A L φ T J ψ S)
    (p : Paint (view M 0) A L φ) (q : Fade (view M 0) univ L)
    (d : Direct M) :
    Paint (view M 0) A J ψ ∧ Fade (view M 0) L J ∧
    entries S + potential A J ψ ≤ potential A L φ ∧
    nodes S + 16*potential A J ψ ≤ 16*potential A L φ + 12*T.length := by
  induction v with
  | nil => exact ⟨p,.refl _ _,by simp [entries],by simp [nodes]⟩
  | @cons L φ i j R ξ P T J ψ S a _ ih =>
    obtain ⟨r,s,_⟩ := (a.report p q).fail P.silent_zero
    obtain ⟨y,u,g,h⟩ := ih s (q.trans r)
    have e := a.cost p d
    refine ⟨y,r.trans u,?_⟩
    simp only [entries,nodes,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem first (v : Series M A univ id T J ψ S)
    (p : Base (view M 0) A univ) (n : A.Nonempty) (d : Direct M) :
    entries S < Fintype.card I ∧ nodes S ≤ 16*Fintype.card I + 12*T.length := by
  obtain ⟨g,_,e,f⟩ := v.count p.initial (.refl _ _) d
  have y := potential_pos g n
  rw [potential_init,card_univ] at e f
  omega

end Series
end FastLDMI.Arms.Dag
