import Rank2.UniformForest.Parallel
import Rank2.UniformForest.Direct

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}


namespace Parallel

variable {V : I → Type} {F : ∀ i, Select A (V i)}
    {σ : I ↪ Fin n} {write : ∀ i, V i → α} {blank : α}
    {x : A K} {y : Storage A K} {N : ℕ}


variable [Fintype I] {pack : ∀ i, V i → β}
    {P : Marks.Pattern A n (Option β)} {taken : Fin n → Bool}

abbrev Trial {I : Type} {V : I → Type} (σ : I ↪ Fin n)
    (pack : ∀ i, V i → β) :=
  Contents σ (fun i => Option.map (pack i)) none

structure Filled (σ : I ↪ Fin n) (pack : ∀ i, V i → β) where
  u : Trial σ pack
  full : ∀ i, (u.read i).isSome

noncomputable def Filled.view (x : Filled σ pack) (i : I) : V i :=
  (x.u.read i).get (x.full i)

omit [Fintype I] in
theorem Filled.stored (x : Filled σ pack) (i : I) :
    x.u.data.get (σ i) = some (pack i (x.view i)) := by
  rw [Contents.correct]
  exact congrArg (Option.map (pack i)) (Option.some_get (x.full i)).symm

omit [Fintype I] in
theorem ready (x : Trial σ pack) (ht : Jobs.Occupies σ taken) :
    (Jobs.check taken x.data).val = true ↔ ∀ i, (x.read i).isSome := by
  refine (Jobs.checked ht x.data).val.trans ?_
  exact forall_congr' fun i => by rw [Contents.correct];simp

open UniformDense in
@[macro_inline] def Ready.assured
    (hp : Ready P (fun i => (F i).attempt) σ (fun i => Option.map (pack i)) none c b)
    (ht : Jobs.Occupies σ taken) :
    FF' (Flow.assured F) (Filled.view (σ:=σ) (pack:=pack)) c (n*(b+1)+51*n+16) := by
  unfold Flow.assured
  refine FF'.pad (hp.collect.play.bind (b':=2+sweepW n 42+1) ?_) ?_
  · intro x
    have hu := Jobs.checked ht x.data
    refine FF'.charge (Jobs.check taken x.data)
      ⟨hu.work,Nat.eq_zero_of_le_zero hu.peak⟩ ?_
    letI : Decidable (∀ i, (x.read i).isSome) := Fintype.decidableForallFintype
    refine FF'.byTag _ (ready x ht) (fun h => ?_) (fun _ => FF'.fail.pad)
    exact FF'.label (view:=Filled.view) (⟨x,h⟩ : Filled σ pack)
  · unfold sweepW
    omega

end Parallel
end Queue
end Rank2.UniformForest
