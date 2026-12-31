import Rank2.UniformForest.Chart

/-! Turn a full family of optional computations into one charged
array sweep. The abstract index of each active slot is proof-only. -/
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

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}


namespace Layout

@[macro_inline] def occupied (v : Layout Y) (i : Fin m) := zone v.physical i i

theorem occupied_iff (v : Layout Y) :
    Jobs.Occupies (Reader.positions Y) v.occupied := by
  intro i
  rw [occupied,zone,decide_eq_true_iff]
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := v.valid.owner_exists h
    exact ⟨j,hj⟩
  · rintro ⟨j,rfl⟩
    exact v.valid.name j _ (Y.forest.tree j).mem

@[macro_inline] def ofRoot (v : Layout Y) (i : Fin m) (h : v.occupied i = true) :
    Ref Y :=
  Ref.point i ((v.occupied_iff i).mp h).choose
    ((v.occupied_iff i).mp h).choose_spec.symm

theorem here (v : Layout Y) (i : Y.nodes) : v.occupied (atRoot Y i) = true :=
  (v.occupied_iff _).mpr ⟨i,rfl⟩

theorem taken (v : Layout Y) (i : Y.nodes) :
    (v.ofRoot (atRoot Y i) (v.here i)).idx = i :=
  distinct_roots Y (v.ofRoot _ _).ok.symm

variable {G : Y.nodes → Select A α}

@[macro_inline] def tryAt (v : Layout Y) (f : ∀ o : Ref Y, FF (G o.idx) c b) :
    Marks.Pattern A m (Option α) where

  step h y i := if e : v.occupied i then
    let t := (attempted (f (v.ofRoot i e))).run h y
    ⟨t.val,t.work+256,t.peak⟩
  else .step none 32
  same := by
    intro K _ _ h g y i
    split
    · next e =>
      have ht := (attempted (f (v.ofRoot i e))).same h g y
      exact ⟨ht.1,congrArg (·+256) ht.2⟩
    exact ⟨rfl,rfl⟩

theorem served (v : Layout Y) (f : ∀ o : Ref Y, FF (G o.idx) c b) :
    (v.tryAt f).Serves (Reader.positions Y) (fun i => (G i).attempt) c (b+2) := by
  intro K _ _ N h x y hx
  constructor
  · intro i
    have hh := v.here i
    simp only [tryAt,Reader.positions,Function.Embedding.coeFn_mk,dite_eq_left hh]
    have he := (attempted (f (v.ofRoot (atRoot Y i) hh))).ok h hx
    obtain ⟨_,ht,hp⟩ := he
    simp only [v.taken,Option.map_id_fun,id_eq] at ht
    exact ⟨_,ht,hp.charge (by decide)⟩
  intro i hi
  have ho := mt (v.occupied_iff i).mp hi
  simp only [tryAt,dite_eq_right ho]
  exact ⟨show 32 ≤ 1024 by decide,rfl⟩

@[macro_inline] def sweep (v : Layout Y) (f : ∀ o : Ref Y, FF (G o.idx) c b) :
    FF' (Flow.assured G) (Jobs.Batch.val (σ:=Reader.positions Y))
      c (m*(b+2+1)+51*m+16) :=
  Jobs.assured (v.tryAt f) (v.served f) v.occupied_iff

end Layout
end Queue
end Rank2.UniformForest
