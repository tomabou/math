import NR53.ViewAdapter
import NR53.ReserveReportCost
import NR53.PaidSplit

/-! Execute one bounded scalar or small record computation against a factored physical table. Only that call is metered at the table width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Panel
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
open Scope
variable {U : Type} {s₀ : Plate F} {r₀' : ℕ} {p : Pane F} {z : Office F} {q : Index}
  {ℓ : I → ℕ} {V : I → Plate F} {A₀ : I → Pane F}

theorem one_cell {Y : Type} {f : U × Grid F → Y} (v : Fixed F f)
    (a : Cell F Y) (u : I → U) (V : I → Plate F) (ℓ : I → ℕ) :
    Paid F (fun i => ((u i,V i),ℓ i))
      (fun i => f (u i,shine (ℓ i) (V i))) (fun i => ((ℓ i:ℝ)+1)) := by
  have s := Wire.var (F:=F) (X:=(U × Plate F) × ℕ × ℕ × ℕ)
  obtain ⟨r,C,h⟩ := wire_shine s.fst.snd s.snd.snd.fst s.snd.snd.snd
  have b := Fixed.var (F:=F) (X:=(U × Plate F) × Sheets F)
  obtain ⟨D,d,g⟩ := (b.fst.fst.pair (b.snd.get (.num 0))).seq v
  have y : Paid F (fun i => (((u i,V i),ℓ i),0))
      (fun i => f (u i,shine (ℓ i) (V i))) (fun i => ((ℓ i:ℝ)+1)) := by
    refine ⟨.scope r (.one a) d,D*(C+1),fun i => ?_⟩
    let j := (u i,V i)
    let m := (j,sheets r (ℓ i) j)
    have z : sheets r (ℓ i) j 0 = shine (ℓ i) (V i) := by
      funext b c;exact congrFun (h _).1 (j,0,b,c)
    have eq : Returns d m (f (u i,shine (ℓ i) (V i))) (d.run m).2 := by
      have w := (g m).1
      change (d.run m).1 = f (u i,sheets r (ℓ i) j 0) at w
      rw [z] at w
      exact Prod.ext w rfl
    obtain ⟨t,e,l⟩ := scope_bound r (.one a) 0 eq
    unfold Returns at e
    rw [e]
    refine ⟨rfl,?_⟩
    have q : 1+r.charge (ℓ i) ≤ (C+1)*(ℓ i+1) := by
      rw [add_mul,one_mul]; have := (h (ℓ i)).2; omega
    have g₀ : t ≤ D*(C+1)*(ℓ i+1) := by
      rw [mul_assoc]
      exact l.trans (Nat.mul_le_mul (g m).2 q)
    change (t:ℝ) ≤ (↑(D*(C+1)):ℝ)*((ℓ i:ℝ)+1)
    exact_mod_cast g₀
  exact (Paid.input.pair ((Fixed.num 0).paid _ (fun _ => by simp))).seq y

end NR53.Reserve.Panel
