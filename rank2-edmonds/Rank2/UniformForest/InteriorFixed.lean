import Rank2.UniformForest.InteriorPayload

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue

namespace Trail.Fixed

@[macro_inline] def index (hr : r.Fits B) (i : Fin m) (hi : B i = true) :
    Fin r.size :=
  ⟨(r.number i).getD 0,by simp [hr.number hi,hr.card]⟩

theorem index_eq (hr : r.Fits B) (i : Fin m) (hi : B i = true) :
    index hr i hi = Component.locate (covers hr) i hi := by
  apply (place r).injective
  rw [Component.locate_eq]
  have hu : index hr i hi =
      Fin.cast hr.card.symm (Component.locate (Component.points_cover B) i hi) := by
    apply Fin.ext
    simp [index, hr.number hi]
  rw [hu]
  exact (hr.atIndex _).trans (by simp)

@[macro_inline] def pin (hr : r.Fits B) (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect r.size) (i : Fin m) :=
  if hi : f i then z.pin (index hr i (hf ▸ hi)) else 0

theorem pin_eq (hr : r.Fits B) (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect r.size) :
    pin hr f hf z = z.pins (covers hr) := by
  subst f
  funext i
  simp [pin,Inner.Defect.pins,index_eq]

variable {X : Code A (Point m)} {S : Code A (Point r.size)}

@[macro_inline] def endpoint (hr : r.Fits B) (f : Fin m → Bool) (hf : f=B)
    (x : EC X c a) (y : EC S c b) (hc : a+b+32 ≤ c) :
    EC (Inner.endpoint (covers hr) X S) c 32 := by
  apply EC.pad
  refine EC.tab (a:=0) ?_ (by simp only [Auto.feeFin];omega)
  · intro i
    by_cases hi : f i = true
    · have h : B i = true := hf ▸ hi
      rw [dite_eq_left h,←index_eq hr i h]
      exact (x.atIdx i (by omega)).add (y.atIdx (index hr i h) (by omega)) (by omega)
    have h : ¬ B i = true := hf ▸ hi
    rw [dite_eq_right h]
    exact x.atIdx i (by omega)
  · simp [Auto.feeFin]

@[macro_inline] def rules (hr : r.Fits B) (s : Path m)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect r.size) (j : Fin p) : Travel.Rules m p :=
  bad s r.size (.inl j) (.inl j) (place r z.i) (place r z.j) z.tag ::
    tie s r (.inl j) (pin hr f hf z)

theorem rules_eq (hr : r.Fits B) (s : Path m) (hs : Exact s T)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect r.size) (j : Fin p) :
    rules hr s f hf z j =
      (z.seal T (covers hr) j).guards .inl := by
  rw [rules,pin_eq,tie_eq hs hr]
  rw [bad_eq hs (Component.mem (covers hr) z.i)
    (Component.mem (covers hr) z.j) hr.card.ge]
  rfl

@[macro_inline] def payload (hr : r.Fits B) (s : Path m) (hs : Exact s T)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect r.size) (j : Fin p)
    (x : EC X c a) (y : EC S c b) (hc : a+b+32 ≤ c) :
    Travel.Payload (z.job T (covers hr) j X S) c 32 where
  mask := f
  correct := hf
  sites := (names r).items
  once := by rw [listed hr];exact nodup_ordered _
  listed := by
    intro i
    rw [listed hr,mem_ordered,Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rules := rules hr s f hf z j
  valid := rules_eq hr s hs f hf z j
  point := endpoint hr f hf x y hc


@[macro_inline] def here (hr : r.Fits B) (s : Path m) (hs : Exact s T)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect (count B)) (j : Fin p)
    (x : EC X c a) {Y₀ : Code A (Point (count B))}
    (y : EC Y₀ c b) (hc : a+b+32 ≤ c) :
    Travel.Payload (z.job T (Component.points_cover B) j X Y₀) c 32 :=
  let F := fun k (σ : Fin k ↪ Fin m) (e : Covers σ B) =>
    ∀ S : Guard (Code A (Point k)), ∀ z : Inner.Defect k, EC S.spec c b →
      Travel.Payload (z.job T e j X S.spec) c 32
  Guard.call (P:=fun S : Code A (Point (count B)) =>
      ∀ z : Inner.Defect (count B), EC S c b →
        Travel.Payload (z.job T (Component.points_cover B) j X S) c 32)
    (Eq.mp (adapt hr F) (fun _ z y => payload hr s hs f hf z j x y hc)) Y₀ z y

end Trail.Fixed
end Rank2.UniformForest.Interior
