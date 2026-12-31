import Rank2.OnlineSecant.Seek

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

variable {α : Type} {f : Fin m → Select A α} {g : I → Select A α}
   {u' : Support m}

@[macro_inline] def masking (u : Support m) (v : α)
    (e : ∀ i, UniformForest.Marks (f i) id c b) :
    UniformForest.Marks.Pattern A m α where
  step h y i := if u i then
    let t := (e i).run h y
    ⟨t.val,t.work+8192,t.peak⟩
  else .step v 32
  same := by
    intro K _ _ h g y i
    split
    · have ht := (e i).same h g y
      exact ⟨ht.1,congrArg (·+8192) ht.2⟩
    exact ⟨rfl,rfl⟩

theorem masked_ok (v : α) (e : ∀ i, UniformForest.Marks (f i) id c b)
    (h : Jobs.Occupies σ u') (hg : ∀ i, f (σ i) = g i) :
    (masking u' v e).Serves σ g c (b+1) := by
  intro K _ _ N hgt x y hx
  constructor
  · intro i
    have hh := (h _).mpr ⟨i,rfl⟩
    simp only [masking,ite_eq_left hh,←hg]
    obtain ⟨_,ht,hp⟩ := (e (σ i)).ok hgt hx
    exact ⟨_,ht,hp.charge (by decide)⟩
  intro i hi
  have ho := mt (h i).mp hi
  simp only [masking,ite_eq_right ho]
  exact ⟨show 32 ≤ 1024 by decide,rfl⟩

def view (σ : I ↪ Fin m) (z : Vector α m) (i : I) := z.get (σ i)

@[macro_inline] def collect [Fintype I] (v : α)
    (e : ∀ i, UniformForest.Marks (f i) id c b)
    (h : Jobs.Occupies σ u') (hg : ∀ i, f (σ i) = g i) :
    UniformForest.Marks (Flow.collect g) (view σ) c (m*(b+1+1)+1) :=
  (masking u' v e).sweep (masked_ok v e h hg)

@[macro_inline] def attemptAt {f : Select A α} (e : FF f c b) :
    UniformForest.Marks f.attempt id c (b+1) :=
  Eq.mp (congrArg (fun z => UniformForest.Marks f.attempt z c (b+1))
    (show Option.map (@id α) = id from Option.map_id_fun)) (attempted e)

@[macro_inline] def assure [Fintype I] (e : ∀ i, FF (f i) c b)
    (h : Jobs.Occupies σ u') (hg : ∀ i, f (σ i) = g i) :
    FF' (Flow.assured g) (Jobs.Batch.val (σ:=σ)) c (m*(b+1+1+1)+51*m+16) :=
  Jobs.assured (masking u' none fun i => attemptAt (e i))
    (masked_ok none (fun i => attemptAt (e i)) h (fun i => congrArg Flow.attempt (hg i))) h

end Rank2.OnlineSecant

