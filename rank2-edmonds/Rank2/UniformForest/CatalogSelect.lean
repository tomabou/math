import Rank2.UniformForest.InteriorSeats

set_option autoImplicit false
namespace Rank2.UniformForest.Catalog
open Online Forest
variable {I R α : Type} {m c b : ℕ} {A : Wire} {view : R → I} {σ : I ↪ Fin m}

theorem here (v : Catalog view σ) (i : I) : v.flag (σ i) = true :=
  (v.valid _).mpr ⟨i,rfl⟩

theorem taken (v : Catalog view σ) (i : I) :
    view (v.atKey (σ i) (v.here i)) = i :=
  σ.injective ((v.code _).symm.trans (v.lift _ _))

variable {G : I → Select A α}

@[macro_inline] def tryAt (v : Catalog view σ) (f : ∀ o : R, FF (G (view o)) c b) :
    Marks.Pattern A m (Option α) where

  step h y i := if e : v.flag i then
    let t := (attempted (f (v.atKey i e))).run h y
    ⟨t.val,t.work+256,t.peak⟩
  else .step none 32
  same := by
    intro K _ _ h g y i
    split
    · next e =>
      have ht := (attempted (f (v.atKey i e))).same h g y
      exact ⟨ht.1,congrArg (·+256) ht.2⟩
    exact ⟨rfl,rfl⟩

theorem served (v : Catalog view σ) (f : ∀ o : R, FF (G (view o)) c b) :
    (v.tryAt f).Serves (σ) (fun i => (G i).attempt) c (b+2) := by
  intro K _ _ N h x y hx
  constructor
  · intro i
    have hh := v.here i
    simp only [tryAt,dite_eq_left hh]
    have he := (attempted (f (v.atKey (σ i) hh))).ok h hx
    obtain ⟨_,ht,hp⟩ := he
    simp only [v.taken,Option.map_id_fun,id_eq] at ht
    exact ⟨_,ht,hp.charge (by decide)⟩
  intro i hi
  have ho := mt (v.valid i).mp hi
  simp only [tryAt,dite_eq_right ho]
  exact ⟨show 32 ≤ 1024 by decide,rfl⟩

@[macro_inline] def sweep [Fintype I] (v : Catalog view σ) (f : ∀ o : R, FF (G (view o)) c b) :
    FF' (Flow.assured G) (Jobs.Batch.val (σ:=σ))
      c (m*(b+2+1)+51*m+16) :=
  Jobs.assured (v.tryAt f) (v.served f) v.valid

end Rank2.UniformForest.Catalog
