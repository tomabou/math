import FastLDMI.Shade.Align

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
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}

def band (X : Stripe V K) (i : V) := covers X (X.m i)

@[simp] theorem in_band : j ∈ band X i ↔ X.m j = X.m i := by simp [band,covers]

theorem band_def (X : Stripe V K) (i : V) : inside (band X i) = group X i :=
  funext fun _ => propext in_band

def spine (D : Finset V) (i : V) (X : Stripe V K) :=
  visit D i (band X i) (X.m i) (X.nodes (X.m i))

theorem step_in (a : Step P J X L o Y M) (k : i ∈ o.scope) :
    band Y i = o.scope := by
  ext; rw [in_band,(a.scope _).mp k,a.scope]

theorem step_sub (a : Step P J X L o Y M) (k : i ∈ o.scope) :
    band X i ⊂ o.scope := by
  refine ⟨fun _ r => (a.closed (in_band.mp r)).mpr k,?_⟩
  cases a with
  | @branch y N h l f b T a z =>
    simp only [emit,covers,mem_filter,mem_univ,true_and] at k
    obtain ⟨j,g,t⟩ := z.branch.split
    intro s
    have e : h ∈ (emit Y h l f b).scope := mem_filter.mpr ⟨mem_univ _,z.fixed⟩
    have n : j ∈ (emit Y h l f b).scope := mem_filter.mpr ⟨mem_univ _,g⟩
    have r := (in_band.mp (s n)).trans (in_band.mp (s e)).symm
    simp only [opening,if_pos g,if_pos z.fixed] at r
    exact t r

theorem visit_in (a : Step P J X L o Y M) (D : Finset V) (k : i ∈ o.scope) :
    spine D i Y = put D o.scope o.hub (Y.nodes o.hub) (spine D i X) := by
  rw [spine,step_in a k,(a.scope _).mp k]
  rw [a.scope] at k
  cases a with
  | @branch y N h l f b T a z =>
    have g : band (opening Y h b a) i = part (covers Y h) b.m (b.m i) := by
      ext j
      rw [in_band,mem_part]
      have r := congrFun (z.inside k) j
      simpa only [covers,mem_filter,mem_univ,true_and,group,region] using r.to_iff
    change Y.m i = h at k
    simp only [spine,g]
    simp only [emit,z.tag,visit,opening,if_pos k,if_pos (z.sub k)]

theorem visit_out (a : Step P J X L o Y M) (D : Finset V) (k : i ∉ o.scope) :
    spine D i Y = spine D i X := by
  rw [a.scope] at k
  cases a with
  | @branch y N h l f b T a z =>
    have g : band (opening Y h b a) i = band Y i := by
      ext j; rw [in_band,in_band]; exact (congrFun (z.outside k) j).to_iff
    change Y.m i ≠ h at k
    simp only [spine,g]
    simp only [opening,if_neg k,z.valid.fixed]

theorem visit_nil (b : Bottom X) (D : Finset V) (i : V) : spine D i X = [] := by
  rw [spine]
  cases w : X.nodes (X.m i) with
  | point | pair => rfl
  | fork => exact (b i _ _ _ _ w).elim


end
end FastLDMI.Shade
