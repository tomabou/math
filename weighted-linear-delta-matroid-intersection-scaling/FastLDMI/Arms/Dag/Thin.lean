import FastLDMI.Arms.Dag.Sharp

/-! # Visiting second-source-only rows in descending order -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J : Finset I} {i j k a b : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K} {u : ℕ}

def Blank (J : Finset I) (x : Col I K) :=
  x.f = 0 ∧ x.e = 0 ∧ ∀ i ∈ J, x.r i = 0

omit [Fintype I] [LinearOrder I] in
theorem Blank.ratio {p q : Col I K} (b : Blank J q) : Ratio J p q :=
  ⟨0,by simp [b.1],by simp [b.2.1],fun _ n => by rw [b.2.2 _ n,zero_mul]⟩

omit [Fintype I] in
theorem Base.delete (b : Base (view M ρ) A L) (n : i ∈ L \ A) (e : (M i).e.val ρ = 0) :
    Fade (view M ρ) L (L.erase i) ∧ A ⊆ L.erase i := by
  obtain ⟨k,z⟩ := mem_sdiff.mp n
  have q := b.special i k z
  refine ⟨⟨erase_subset _ _,?_⟩,fun j v =>
    mem_erase.mpr ⟨fun w => z (w ▸ v),b.sub v⟩⟩
  intro j m u
  have h : j = i := Classical.byContradiction fun a => u (mem_erase.mpr ⟨a,m⟩)
  subst j
  exact Col.ext q.1 e (funext q.2)

inductive Thin (M : I → Symbol I K) (A : Finset I) (x y : Symbol I K) :
    Finset I → Finset I → Script I K → Prop
  | done {L} : (∀ i ∈ L \ A, x.r i = 0) → Thin M A x y L L (.lift A y (.say x.e))
  | step {L J P i} : High (L \ A) (x.atRow 0) i → Thin M A x y (L.erase i) J P →
      Thin M A x y L J (.fork (.add i (.lift A y (.say (M i).e))) P)

namespace Thin

omit [Fintype I] in
theorem terminates (M : I → Symbol I K) (A : Finset I) (x y : Symbol I K) (L : Finset I) :
    ∃ J P, Thin M A x y L J P := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases choose_high (L \ A) (x.atRow 0) with z|⟨i,e⟩
    · exact ⟨_,_,.done z⟩
    obtain ⟨J,P,v⟩ := ih _ (erase_ssubset (mem_sdiff.mp e.1).1)
    exact ⟨_,_,.step e v⟩

omit [Fintype I] in
theorem space (q : Thin M A x y L J P) (d : Direct M) :
    P.count + J.card = L.card+1 ∧ P.size + 5*J.card ≤ x.e.size + 5*L.card + 2 := by
  induction q with
  | done => simp [Script.count,Script.size];omega
  | step h _ ih =>
    simp only [Script.count,Script.size,d _,Term.size]
    have l := (mem_sdiff.mp h.1).1
    rw [card_erase_of_mem l] at ih
    have g := card_pos.mpr (show Finset.Nonempty _ from ⟨_,l⟩)
    omega

theorem sound (q : Thin M A x y L J P) (b : Base (view M ρ) A L)
    (a : ¬Ordinary A (x.atRow ρ)) (m : Ordinary A (y.atRow ρ)) :
    Sharp M L x y ρ P ∧ (P.Silent ρ →
      Fade (view M ρ) L J ∧ A ⊆ J ∧ Blank J (x.atRow ρ)) := by
  induction q with
  | done l =>
    refine ⟨Sharp.direct b a m l,fun n => ⟨.refl _ _,b.sub,(unreachable.mp a).1,n,?_⟩⟩
    intro i k
    by_cases j : i ∈ A
    · exact (unreachable.mp a).2 i j
    exact l _ (mem_sdiff.mpr ⟨k,j⟩)
  | @step L J P i h _ ih =>
    have z (e : (M i).e.val ρ = 0) := b.delete h.1 e
    have y (e : (M i).e.val ρ = 0) := ih (b.trim (z e).1.sub (z e).2)
    refine ⟨(Sharp.one b a m h).both (fun n => (y n).1.restore b.upper (z n).1),?_⟩
    intro n
    obtain ⟨d,k,w⟩ := (y n.1).2 n.2
    exact ⟨(z n.1).1.trans d,k,w⟩

end Thin
end FastLDMI.Arms.Dag
