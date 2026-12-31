import Rank2.UniformForest.Compact
import Rank2.UniformForest.SerialPorts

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


theorem map_present (f : I → Option α) (l : List I) :
    l.filterMap f = (l.filter (fun i => (f i).isSome)).filterMap f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filter_cons]
    cases h : f i <;> simp [h,←ih]

theorem packed [Fintype I] {σ : I ↪ Fin n} {f : Fin n → Option α} {key : I → ℕ}
    {value : I → α} (hs : ∀ i, key i = (σ i).val)
    (hv : ∀ i, f (σ i) = some (value i))
    (he : ∀ i, i ∉ Set.range σ → f i = none) :
    (List.finRange n).filterMap f = (serial key).map value := by
  have hu : Jobs.Occupies σ (fun i => (f i).isSome) := by
    intro i
    by_cases hi : i ∈ Set.range σ
    · obtain ⟨u,rfl⟩ := hi
      exact iff_of_true (by simp [hv]) ⟨u,rfl⟩
    · simp [hi,he i hi]
  rw [map_present,serial_physical hu hs,List.filterMap_map]
  have hf : f ∘ σ = some ∘ value := funext hv
  rw [hf]
  simp

end Ports
end Queue
end Rank2.UniformForest
