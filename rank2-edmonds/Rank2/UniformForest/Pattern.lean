import Rank2.UniformForest.All
import Rank2.UniformForest.Reader

/-! One-flag branch and lifting a family of selectors over arbitrary
indices with an integer address into a fully computed compact vector. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

def pick (r : Run Bool) (a b : α) : Run α :=
  ⟨if r.val then a else b,r.work+8,r.peak⟩

theorem pick_same {r t : Run Bool} (h : Online.Same r t) (a b : α) :
    Online.Same (pick r a b) (pick t a b) := by
  simp only [pick,Online.Same,h.1,h.2,and_self]

theorem pick_ok {p : Code A Flag} {r : Run Bool} (l t : α)
    (hp : Sim N c b Flag r (p.run h x)) (hc : b+1 ≤ c) :
    Names N c 1 h (Flow.branch p (Flow.label l) (Flow.label t)) x
      (pick r l t).val (pick r l t) := by
  obtain ⟨w,ht,hw⟩ := Names.branch (l:=l) (r:=t) hp hc
  exact ⟨w,ht,hw.mono le_rfl (Nat.zero_le _)⟩

namespace Marks

abbrev Cells (A : Wire) (m : ℕ) (α : Type) :=
  ∀ {K : Type} [Field K] [DecidableEq K],
    (K → ℕ) → Storage A K → Fin m → Run α

structure Pattern (A : Wire) (m : ℕ) (α : Type) where
  step : Cells A m α
  same : ∀ {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ)
    (y : Storage A K) (i : Fin m), Online.Same (step h y i) (step g y i)

namespace Pattern

variable {g : I → Select A α} {σ : I ↪ Fin m}

def Serves (a : Pattern A m α) (σ : I ↪ Fin m) (g : I → Select A α) (c b : ℕ) :=
  ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : K → ℕ)
    {x : A K} {y : Storage A K}, Rep N A y x →
    (∀ i, Names N c b h (g i) x (a.step h y (σ i)).val (a.step h y (σ i))) ∧
      Names.Idle σ (a.step h y)

@[macro_inline] def sweep [Fintype I] (a : Pattern A m α) (ha : a.Serves σ g c b) :
    Marks (Flow.collect g) (fun z : Vector α m => fun i => z.get (σ i)) c (m*(b+1)+1) where
  run h y := fill (a.step h y)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨he,hi⟩ := ha h hx
    have hv : (fun i => (fill (a.step h y)).val.get (σ i)) =
        fun i => (a.step h y (σ i)).val := funext fun i => Measure.value _ _
    rw [hv]
    exact Names.collect he hi
  same := by
    intro K _ _ h g y
    have he := fill_same (f:=a.step h y) (f':=a.step g y)
      (fun i => ⟨(a.same h g y i).1,(a.same h g y i).2⟩)
    exact ⟨he.val,he.work⟩

end Pattern
end Marks
end Rank2.UniformForest
