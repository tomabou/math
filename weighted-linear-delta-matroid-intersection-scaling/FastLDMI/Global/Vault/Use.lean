import FastLDMI.Global.Vault.Same

/-! # Changing unused rows of a solver certificate -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}


namespace Same
variable (f : Same C X Y)
include f

theorem solved (z : Solved P (inside C) h q L X)
    (g : h ∈ C) : Solved P (inside C) h q L Y := by
  refine ⟨⟨f.contained z.supported,?_,(f.price h g).symm.trans z.center,?_,?_⟩,?_⟩
  · intro i j p r t
    exact z.distinct _ _ p r ((f.height i p).trans (t.trans (f.height j r).symm))
  · intro W _ _ e a
    rw [show Y.transform.submatrix e e = X.transform.submatrix e e from
        Matrix.ext fun i j => congrFun (f.transform _ (a.mem i)).symm _,
      show Y.physical.submatrix e e = X.physical.submatrix e e from
        Matrix.ext fun i j => congrFun (f.physical _ (a.mem i)).symm _]
    exact z.factors a
  · intro W _ _ e a
    rw [show Y.price ∘ e = X.price ∘ e from funext fun i => (f.price _ (a.mem i)).symm,
      show Y.transform.submatrix e e = X.transform.submatrix e e from
        Matrix.ext fun i j => congrFun (f.transform _ (a.mem i)).symm _,
      show Y.grade.submatrix e e = X.grade.submatrix e e from
        Matrix.ext fun i j => congrFun (f.grade _ (a.mem i)).symm _]
    exact z.grading a
  intro W _ _ e a k t
  rw [← f.reading a]
  exact z.correct a _ t

theorem token (z : Signal.Token P (inside C) h q L X D i) :
    Signal.Token P (inside C) h q L Y D i := by
  obtain ⟨U,u,v,e,k,j,s,n,a,z⟩ := z
  exact ⟨U,u,v,e,k,j,s,n,a,f.reading s ▸ z⟩

theorem signal (raw : W → V) (g : h ∈ C) (y : j ∈ C) (w : r₀ ∈ C.image d.real)
    (z : Function.LeftInverse raw d.real) (n : ℕ) :
    (Signal.signal raw X h j).value n r₀ =
    (Signal.signal raw Y h j).value n r₀ := by
  obtain ⟨i,t,rfl⟩ := mem_image.mp w
  simp [Signal.signal,Shadow.score,Shadow.charge,z i,f.price i t,f.price h g,f.price j y,
    f.height i t,f.height j y]

theorem passes (g : h ∈ C) (z : Stock γ d)
    (u : Signal.Passes P (inside C) h q M X x L Z D d.owner j gift.up.test)
    (w : gift.up.active = C.image d.real) :
    Signal.Passes P (inside C) h q M Y x L Z D d.owner j gift.up.test := by
  constructor
  · rintro _ ⟨i,a,e,rfl⟩
    exact Signal.start gift.up.test 0 d.owner Y h i
  rintro _ ⟨i,a,e,rfl⟩ k y
  obtain ⟨v,b,p⟩ := u.step _ ⟨_,f.symm.token a,e,rfl⟩ k y
  refine ⟨v,b,?_⟩
  intro t n r h'
  have r₁ : r ∈ C.image d.real := w ▸ h'.1
  rw [← f.signal _ g a.mem r₁ z.back n]
  exact p t n r h'

end Same

end
end FastLDMI.Global.Vault
