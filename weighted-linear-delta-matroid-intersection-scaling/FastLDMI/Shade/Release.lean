import FastLDMI.Shade.Layer

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

theorem source_eq (z : Pending P x L) (g : scatter x i = scatter x j) :
    x.m i = x.m j := (z.same i).symm.trans ((congrArg _ g).trans (z.same j))

theorem group_eq (z : Pending P x L) (C : Finset V) (i : V) :
    part C (scatter x) (scatter x i) =
      part (part C x.m (x.m i)) (scatter x) (scatter x i) :=
  (narrowing (fun _ g => source_eq z g) C).symm

theorem release_closed (z : Pending P x L) (D C : Finset V) (a : below x i = none) :
    travel D C i (release x) = travel D C i x := by
  have w : scatter x i = x.m i := by rw [scatter,a]
  have e : part C (scatter x) (scatter x i) = part C x.m (x.m i) := by
    ext j
    simp only [mem_part]
    exact ⟨fun g => ⟨g.1,source_eq z g.2⟩,fun g =>
      ⟨g.1,by rw [scatter,below_eq g.2,a,g.2,w]⟩⟩
  rw [w] at e
  simp only [travel,release,e,w,recover,below_eq (z.fixed i),a]

theorem release_open (z : Pending P x L) (D C : Finset V) (a : below x i = some (y,f)) :
    travel D C i (release x) = travel D (part C x.m (x.m i)) i y := by
  have e : part C (scatter x) (scatter x i) = part (part C x.m (x.m i)) y.m (y.m i) := by
    rw [group_eq z]
    apply filter_congr
    intro j p
    rw [scatter,below_eq (mem_part.mp p).2,a,scatter,a]
  have g : scatter x i = y.m i := by rw [scatter,a]
  rw [g] at e
  have d := below_eq (z.same i)
  rw [g] at d
  simp only [travel,release,e,recover,d,a,g]

theorem release_edit (z : Pending P x L) (D C : Finset V) (i : V) :
    Edit D (part C x.m (x.m i)) (travel D C i x)
      (travel D C i (release x)) := by
  by_cases a : below x i = none
  · rw [release_closed z D C a]; exact Edit.id ..
  unfold below at a
  cases e : x.nodes (x.m i) with
  | point | pair => rw [e] at a; exact (a rfl).elim
  | fork l f b a₁ =>
    have h : l = 0 := by by_contra t; exact a (by rw [e,packet,if_neg t])
    have k : below x i = some (⟨b,a₁⟩,f) := by simp [below,e,packet,h]
    rw [release_open z D C k,travel,e,visit]
    exact erase_edit ..


end
end FastLDMI.Shade
