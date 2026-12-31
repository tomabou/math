import Rank2.UniformForest.RootSweep

/-! A dependent label per occupied address. The representation can
forget all dependent proofs. It keeps the vacant addresses explicit. -/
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


structure Contents (σ : I ↪ Fin n) (write : ∀ i, V i → α) (blank : α) where
  data : Vector α n
  fits : ∀ i, ∃ z, data.get (σ i) = write i z
  empty : ∀ j, j ∉ Set.range σ → data.get j = blank

namespace Contents

noncomputable def read (u : Contents σ write blank) (i : I) := (u.fits i).choose

theorem correct (u : Contents σ write blank) (i : I) :
    u.data.get (σ i) = write i (u.read i) := (u.fits i).choose_spec

end Contents

structure Ready (P : Marks.Pattern A n α) (F : ∀ i, Select A (V i))
    (σ : I ↪ Fin n) (write : ∀ i, V i → α) (blank : α) (c b : ℕ) : Prop where
  store : ∀ {K : Type} [Field K] [DecidableEq K]
    (h : K → ℕ) (y : Storage A K) (i : I),
    ∃ z, (P.step h y (σ i)).val = write i z

  idle : ∀ {K : Type} [Field K] [DecidableEq K]
    (h : K → ℕ) (y : Storage A K) (j : Fin n), j ∉ Set.range σ →
    (P.step h y j).val = blank ∧ (P.step h y j).work ≤ 1024 ∧ (P.step h y j).peak = 0
  good : ∀ {K : Type} [Field K] [DecidableEq K]
    (h : K → ℕ) {N : ℕ} {x : A K} {y : Storage A K},
    Rep N A y x → ∀ i z, (P.step h y (σ i)).val = write i z →
      Names N c b h (F i) x z (P.step h y (σ i))

variable {P : Marks.Pattern A n α}

namespace Ready

@[macro_inline] def sweep (hp : Ready P F σ write blank c b)
    (h : K → ℕ) (y : Storage A K) : Run (Contents σ write blank) :=
  let t := fill (P.step h y)
  ⟨⟨t.val, by intro i; change ∃ z, (fill _).val.get _ = _; rw [Measure.value];exact hp.store h y i,
      fun j hj => (Measure.value _ _).trans (hp.idle h y j hj).1⟩,t.work,t.peak⟩

@[macro_inline] def collect [Fintype I] (hp : Ready P F σ write blank c b) :
    Marks (Flow.collect F) (Contents.read (σ:=σ) (write:=write) (blank:=blank))
      c (n*(b+1)+1) where
  run h y := hp.sweep h y

  ok := by
    intro K _ _ N h x y hx
    have hi : Names.Idle σ (P.step h y) := fun j hj => (hp.idle h y j hj).2
    have here (i : I) := hp.good h hx i ((hp.sweep h y).val.read i)
      ((Measure.value (P.step h y) (σ i)).symm.trans ((hp.sweep h y).val.correct i))
    choose w hw hpay using here
    refine ⟨_,?_,hi.paid hpay⟩
    rw [show (hp.sweep h y).peak = _ from hi.peak]
    exact Trace.collect hw
  same := by
    intro K _ _ h g y
    have he := UniformDense.fill_same (f:=P.step h y) (f':=P.step g y)
      (fun i => ⟨(P.same h g y i).1,(P.same h g y i).2⟩)
    have ext : ∀ a d : Contents σ write blank, a.data = d.data → a=d := by
      rintro ⟨a,_,_⟩ ⟨d,_,_⟩ e
      cases (show a=d from e)
      rfl
    exact ⟨ext _ _ he.val,he.work⟩

end Ready
end Parallel
end Queue
end Rank2.UniformForest
