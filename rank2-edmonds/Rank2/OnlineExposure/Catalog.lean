import Rank2.OnlineExposure.Expression
import Rank2.Internal.AuditSheet

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner Audit Expose.Polys 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Program

/-- A fixed finite table. Its entries depend solely on the six-site
polynomials. Both the meshes and integer recipes contain only data.
No input dimensions or field elements occur in the table. -/
structure Catalog where
  D : ℕ
  s : ℕ
  t : ℕ
  slots : Vector (Slot 6) s
  terms : Vector Term s
  patterns : Vector (Vector Samples 6) t
  hD : D = Device.degree
  hs : s = Fintype.card (Slot 6)
  ht : t = Fintype.card (Pattern 6)
  meaning : ∀ i : Fin s, terms[i] = recipeFor slots[i]
  slot : ∀ z, ∃ i : Fin s, slots[i] = z
  pattern : ∀ z : Pattern 6, ∃ i : Fin t, (fun j : Fin 6 => patterns[i][j]) = z

namespace Catalog

theorem exists_table : Nonempty Catalog := by
  classical
  let a := (Fintype.equivFin (Slot 6)).symm
  let b := (Fintype.equivFin (Pattern 6)).symm
  refine ⟨⟨Device.degree,_,_,Vector.ofFn a,Vector.ofFn (fun i => recipeFor (a i)),
    Vector.ofFn (fun i => Vector.ofFn (b i)),rfl,rfl,rfl,?_,?_,?_⟩⟩
  · intro i;simp
  · intro z;exact ⟨a.symm z,by simp⟩
  intro z
  exact ⟨b.symm z,by simp⟩

variable (C : Catalog)

def length (m : ℕ) := (19*m+C.t)*C.s

theorem length_eq (m : ℕ) : C.length m = Device.count m := by
  simp [length,Device.count,Device.Key,C.ht,C.hs]

def expandKey (m : ℕ) :
    Fin (C.length m) ≃ (Fin (19*m) ⊕ Fin C.t) × Fin C.s :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _))

def split (m : ℕ) (i : Fin (Device.count m)) :=
  C.expandKey m ⟨i.val,(C.length_eq m).symm ▸ i.isLt⟩

def key (m : ℕ) (i : Fin (Device.count m)) : Device.Key m :=
  let p := C.split m i
  (p.1.map id (fun k => fun j : Fin 6 => C.patterns[k][j]),C.slots[p.2])

theorem key_surjective (m : ℕ) : Function.Surjective (C.key m) := by
  rintro ⟨p,s⟩
  obtain ⟨i,hi⟩ := C.slot s
  have h (a : (Fin (19*m) ⊕ Fin C.t) × Fin C.s) :
      C.split m (Fin.cast (C.length_eq m) ((C.expandKey m).symm a)) = a := by
    simp [split]
  cases p with
  | inl j =>
    exact ⟨Fin.cast (C.length_eq m) ((C.expandKey m).symm (.inl j,i)),by
      simp [key,h,hi]⟩
  | inr θ =>
    obtain ⟨l,hl⟩ := C.pattern θ
    exact ⟨Fin.cast (C.length_eq m) ((C.expandKey m).symm (.inr l,i)),by
      simp [key,h,hi];exact hl⟩

def layout (a : Lanes.Data m) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6)
    (i : Fin (Device.count m)) : Slice m :=
  Lanes.requests a σ J l (C.key m i)

theorem associated (a : Lanes.Data m) (σ : Fin 6 → Fin m) (J : Finset (Fin 6))
    (l : Fin 6) (i : Fin (Device.count m)) :
    C.terms[(C.split m i).2] = recipeFor (C.layout a σ J l i).slot := by
  rw [C.meaning]
  unfold layout key
  dsimp only
  cases (C.split m i).1 <;> rfl

end Catalog


end Program

end Rank2.OnlineExposure
