import Rank2.UniformForest.Filled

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


variable {taken : Fin n → Bool} {tag : (j : Fin n) → taken j → I}

abbrev Tile (F : ∀ i, Select A (V i)) (tag : (j : Fin n) → taken j → I)
    (c b : ℕ) := ∀ j hj, Marks (F (tag j hj)) id c b

@[macro_inline] def parallel (write : ∀ i, V i → α) (blank : α)
    (job : Tile F tag c b) : Marks.Pattern A n α where
  step h y j := if hj : taken j then
    let t := (job j hj).run h y
    ⟨write (tag j hj) t.val,t.work+384,t.peak⟩
  else .step blank 128
  same := by
    intro K _ _ h g y j
    split
    · next hj =>
      have ht := (job j hj).same h g y
      exact ⟨congrArg (write (tag j hj)) ht.1,congrArg (·+384) ht.2⟩
    exact ⟨rfl,rfl⟩

theorem eq_tag (ht : Jobs.Occupies σ taken)
    (hs : ∀ j hj, σ (tag j hj) = j) (i : I) :
    tag (σ i) ((ht _).mpr ⟨i,rfl⟩) = i :=
  σ.injective (hs _ _)

theorem tiles (hw : ∀ i, Function.Injective (write i)) (blank : α)
    (job : Tile F tag c b) (ht : Jobs.Occupies σ taken)
    (hs : ∀ j hj, σ (tag j hj) = j) :
    Ready (parallel write blank job) F σ write blank c (b+1) := by
  constructor
  · intro K _ _ h y i
    have hi := (ht (σ i)).mpr ⟨i,rfl⟩
    simp only [parallel,dite_eq_left hi]
    generalize (job (σ i) hi).run h y = u'
    revert u'
    rw [eq_tag ht hs i]
    exact fun u => ⟨u.val,rfl⟩
  · intro K _ _ h y j hj
    have ho := mt (ht j).mp hj
    simp only [parallel,dite_eq_right ho]
    exact ⟨rfl,show 128 ≤ 1024 by decide,rfl⟩
  · intro K _ _ h N x y hx i z hz
    have hi := (ht (σ i)).mpr ⟨i,rfl⟩
    simp only [parallel,dite_eq_left hi] at hz ⊢
    have hw' := (job (σ i) hi).ok h hx
    obtain ⟨w,tw,pw⟩ := hw'
    refine ⟨w,?_,pw.charge (by decide)⟩
    dsimp only [id_eq] at tw
    generalize (job (σ i) hi).run h y = u' at tw hz ⊢
    revert u'
    rw [eq_tag ht hs i]
    intro u' tw hz
    rw [hw _ hz] at tw
    exact tw

end Parallel
end Queue
end Rank2.UniformForest
