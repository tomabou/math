import Rank2.UniformForest.ByTag
import Rank2.UniformForest.Catch
import Rank2.UniformForest.Spots
import Rank2.UniformForest.Pattern
import Rank2.OnlineLocal.Forest

/-! A total pass over an indexed family, followed by a single
physical check for unsuccessful jobs. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}

namespace Jobs

structure Batch (σ : I ↪ Fin m) (α : Type) where
  data : Vector (Option α) m
  full : ∀ i, (data.get (σ i)).isSome

variable {σ : I ↪ Fin m} {u : Fin m → Bool} {F : I → Select A α}

def Batch.val (z : Batch σ α) (i : I) := (z.data.get (σ i)).get (z.full i)

def Occupies (σ : I ↪ Fin m) (u : Fin m → Bool) := ∀ i, u i = true ↔ i ∈ Set.range σ

def check (u : Fin m → Bool) (x : Vector (Option α) m) :=
  Activation.every fun i => Run.step (!u i || (x.get i).isSome) 40

theorem checked (hu : Occupies σ u) (x : Vector (Option α) m) :
    Post (check u x) (sweepW m 42) 0
      (fun a => a=true ↔ ∀ i, (x.get (σ i)).isSome) := by
  have ht := Activation.every_ok (P:=fun i => u i=true → (x.get i).isSome=true)
    (f:=fun i => Run.step (!u i || (x.get i).isSome) 40) (w:=40)
    (fun i => ⟨by cases u i <;> simp [Run.step],le_rfl,le_rfl⟩)
  refine ht.imp (fun a ha => ha.trans ⟨?_,?_⟩)
  · exact fun h i => h _ ((hu _).mpr ⟨i,rfl⟩)
  · intro h i hi
    obtain ⟨j,rfl⟩ := (hu _).mp hi
    exact h j

@[macro_inline] def assured [Fintype I] (P : Marks.Pattern A m (Option α))
    (hp : P.Serves σ (fun i => (F i).attempt) c b)
    (hu : Occupies σ u) :
    FF' (Flow.assured F) (Batch.val (σ:=σ)) c (m*(b+1)+51*m+16) := by
  unfold Flow.assured
  refine FF'.pad ((P.sweep hp).play.bind (b':=2+sweepW m 42+1) ?_) ?_
  · intro x
    have ht := checked hu x
    refine FF'.charge (check u x) ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩ ?_
    refine FF'.byTag _ ht.val ?_ ?_
    · intro h
      exact FF'.label (view:=Batch.val (σ:=σ)) ⟨x,h⟩
    · intro _
      exact FF'.fail.pad
  · unfold sweepW
    omega

end Jobs
end Rank2.UniformForest
