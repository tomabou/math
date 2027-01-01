import FastLDMI.Basin.Screen

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}


def slots (S : Finset (Fin a)) : Finset (Seat a) := insert (hub a) (S.image seat)

def live (d : Axis V) (δ : Finset V) (m : V → V) (a : ℕ) (N : List (Block V K)) :=
  slots (openSet d univ δ m N a).result

def visible (o : Many.Extended.Reply V K) : Stop V n → Bool
  | .inl i => !o.omitColumn i.val
  | .inr _ => true

variable {S : Finset (Fin a)} {ρ : Seat a → K} {ξ : Stop V n → K}

theorem room (S : Finset (Fin a)) : slots S ⊆ univ.erase (gap a) := by
  intro i y
  rcases mem_insert.mp y with rfl|u
  · exact mem_erase.mpr ⟨(hub_lt a).ne,mem_univ _⟩
  obtain ⟨_,_,rfl⟩ := mem_image.mp u
  exact mem_erase.mpr ⟨((seat_lt _).trans (hub_lt a)).ne,mem_univ _⟩

theorem allowed : Cull.Allowed (slots S) ρ ↔ ρ (gap a) = 0 ∧ Cull.Allowed S (ρ ∘ seat) := by
  constructor
  · intro z
    refine ⟨z _ (fun u => (mem_erase.mp (room S u)).1 rfl),?_⟩
    intro i m
    apply z
    intro k
    obtain ⟨j,h,d⟩ := mem_image.mp ((mem_insert.mp k).resolve_left (seat_lt i).ne)
    exact m (strict.injective d ▸ h)
  rintro ⟨h,q⟩ i u
  rcases split i with ⟨i,rfl⟩|rfl|rfl
  · exact q _ (fun x => u (mem_insert_of_mem (mem_image_of_mem seat x)))
  · exact (u (mem_insert_self ..)).elim
  exact h

namespace Fit
include w

theorem erase : erased δ m t = t ∩ δ := by
  ext i
  refine ⟨fun j => mem_inter.mpr ⟨(mem_filter.mp j).1,(mem_filter.mp j).2.1⟩,?_⟩
  intro j
  obtain ⟨y,z⟩ := mem_inter.mp j
  exact mem_filter.mpr ⟨y,z,w.toGrown.many.closed i y z⟩

theorem clean (g : V → K) (x : blank δ g) :
    Cull.Allowed (live d δ m a N) (TF.row (place p v) g) ∧
      Reef.Allow (visible o) (Atoll.fresh F g) := by
  constructor
  · refine allowed.mpr ⟨by simp [TF.row,place],?_⟩
    have e : (TF.row (place p v) g) ∘ seat = TF.row v g := by ext;simp [place,TF.row]
    rw [e,←marked_zero]
    exact w.links.restrict w.march (subset_univ _) (fun i n => x _ (mem_filter.mp n).2.1)
  rintro (i|i) z
  · exact Shield.vanish (fun _ m => x _ (mem_filter.mp m).2.1)
      (w.hidden.vanish i (by simpa [visible] using z))
  contradiction

end Fit


end
end FastLDMI.Basin
