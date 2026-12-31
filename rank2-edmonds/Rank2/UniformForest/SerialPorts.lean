import Rank2.UniformForest.Ports
import Rank2.UniformForest.Schedule

/-! The stored order agrees with the old finite selection order,
including ties in the order of retained crossing records. -/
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

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}


theorem serial_physical [Fintype I] {σ : I ↪ Fin n} {occ : Fin n → Bool}
    (hu : Jobs.Occupies σ occ) {key : I → ℕ}
    (hs : ∀ i, key i = (σ i).val) :
    (List.finRange n).filter occ = (serial key).map σ := by
  let f : Stream I := ⟨Fintype.card I,Rebuild.schedule σ⟩
  have ht := Activation.monotone σ.injective
  have hf : f.Sorted key := by
    refine ⟨?_,(Rebuild.schedule σ).surjective⟩
    intro i j h
    rw [Function.comp_apply,Function.comp_apply,hs,hs]
    exact ht h
  rw [←hf.serial_eq,Stream.items,List.map_ofFn]
  have h1 : (List.finRange n).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj e
    simpa using e.le
  have h2 : (List.ofFn (σ ∘ f.get)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj e
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact (ht (show (⟨i,_⟩ : Fin (Fintype.card I)) < ⟨j,_⟩ from e)).le

  apply List.Perm.eq_of_pairwise' (h1.filter occ) h2
  refine List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (List.nodup_ofFn.mpr (σ.injective.comp hf.get.1)) |>.mpr ?_
  intro j
  simp only [List.mem_filter,List.mem_finRange,true_and,List.mem_ofFn,
    Function.comp_apply,hu j]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := hf.onto i
    exact ⟨a,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩

theorem active_roots (l : Layout Y) :
    (List.finRange m).filter l.occupied =
      (serial (Archive.priority Y)).map (atRoot Y) :=
  serial_physical l.occupied_iff (fun _ => rfl)

end Ports
end Queue
end Rank2.UniformForest
