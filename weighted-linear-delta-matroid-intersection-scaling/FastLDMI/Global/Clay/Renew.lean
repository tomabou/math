import FastLDMI.Global.Clay.Exchange
import FastLDMI.Global.Finder.Unchanged

/-! # Local search data are invariant under equal quiet observations -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
     {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}

open Delivery
variable {gift : Gift V W K} {S : Finset ℕ} {lo : Finset V}
    {G' E' : Matrix W V K} {Z' : Info V K} {σ τ : Stage W K} {raw : W → V}

variable (t₀ : Installed γ H C h w₀ X Y s op u p src p₀ gift)
    (v₀ : Good γ C h ι w₀)


variable {x' : Bed V K} {φ' : V → K} {e' : U → V}
    (a : Quiet.Mirror (inside C) h h φ φ' x x')

theorem refl (C : Finset V) (h : V) (φ : V → K) (x : Bed V K) :
    Quiet.Mirror (inside C) h h φ φ x x :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

include a

theorem trans {x'' : Bed V K} {φ'' : V → K}
    (b : Quiet.Mirror (inside C) h h φ' φ'' x' x'') :
    Quiet.Mirror (inside C) h h φ φ'' x x'' :=
  ⟨rfl,fun i p => (b.parts i p).trans (a.parts i p),
    fun i p => (b.quoted i p).trans (a.quoted i p),
    fun i p => (b.row i p).trans (a.row i p),
    fun i j p q => (b.contacts i j p q).trans (a.contacts i j p q)⟩

theorem parts (i : V) : part C x'.m i = part C x.m i := by
  ext j
  rw [mem_part,mem_part]
  exact and_congr_right fun p => by rw [a.parts j p]

theorem groups : sons C x'.m = sons C x.m := by
  ext j
  rw [mem_sons,mem_sons]
  exact and_congr_right fun p => by rw [a.parts j p]

variable (sc : Span (inside C) e)
include sc

theorem cross : X.contact x' e = X.contact x e := by
  have v : cutB e x' = cutB e x :=
    Matrix.ext fun i j => a.contacts _ _ (sc.mem i) (sc.mem j)
  rw [Info.contact,Info.contact,v]

theorem strip : X.probe x' e k φ' = X.probe x e k φ := by
  have r : φ' ∘ e = φ ∘ e := funext fun i => a.row _ (sc.mem i)
  have v : x'.q ∘ e = x.q ∘ e := funext fun i => a.quoted _ (sc.mem i)
  rw [Info.probe,Info.probe,cutF,cutF,r,v]

theorem frame (f : Badge.Frame X x e s) : Badge.Frame X x' e s :=
  ⟨fun i => (f.hub i).trans (a.parts _ (sc.mem i)).symm,f.usable,f.height⟩

omit sc in
theorem fork {price : U → ℤ}
    (f : Badge.Fork (inside C) X Y e k p x φ l₀ s u price) :
    Badge.Fork (inside C) X Y e k p x' φ' l₀ s u price := by
  have e₁ := strip (X:=X) (k:=k) a f.span
  have e₂ := cross (X:=X) a f.span
  have e₃ : φ' ∘ e = φ ∘ e := funext fun i => a.row _ (f.span.mem i)
  have j : X.jump x' e k p φ' l₀ u price = X.jump x e k p φ l₀ u price := by
    rw [Info.jump,Info.jump,e₁,e₃]
  refine ⟨f.span,frame a f.span f.layout,?_,?_,f.stamp,f.off,f.rates,?_,?_⟩
  · rw [e₁];exact f.pivot
  · rw [e₁,e₂,a.quoted _ (f.span.mem k)];exact f.exact
  · rw [j];exact f.physical
  rw [j,e₃];exact f.transform

end
end FastLDMI.Global.Clay
