import GMP.Locality.Graph

/-!
# Every selected label forces its four endpoint positions

The argument applies to any procedure that returns a feasible set
at fixed dimensions. The result need not be a maximum. The support
condition is stated for all completions with the same dimensions.
-/

namespace GMP.Execution.Locality

open Ownership Finset Endpoints

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)} {s : Finset ℕ}

/-- Fixing the positions in s ensures that J remains feasible. -/
def Keeps (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (s : Finset ℕ) : Prop :=
  ∀ b : Array ℕ, ∀ good : Valid n m b, (∀ i ∈ s, (GMP.encode G).2[i]? = b[i]?) →
    (graph good).Feasible J

theorem Keeps.covers (h : Keeps G J s) (i : ℕ) (hi : i < 4*m)
    (selected : (⟨i/4,by omega⟩ : Fin m) ∈ J) : i ∈ s := by
  by_contra miss
  obtain ⟨b,good,same,fail⟩ := make_loop_of_mem (encode_valid G) i hi selected
  exact fail (h b good (fun j hj => same j (fun eq => miss (eq ▸ hj))))

theorem Keeps.card (h : Keeps G J s) : 4*J.card ≤ s.card := by
  let D := J ×ˢ range 4
  let slot := fun u : Fin m × ℕ => 4*u.1.val + u.2
  have inj : Set.InjOn slot (D : Set (Fin m × ℕ)) := by
    rintro ⟨p,i⟩ hi ⟨q,j⟩ hj eq
    have a : i < 4 := mem_range.mp (mem_product.mp hi).2
    have b : j < 4 := mem_range.mp (mem_product.mp hj).2
    dsimp only [slot] at eq
    exact Prod.ext (Fin.ext (show p.val = q.val by omega)) (show i = j by omega)
  have covered : D.image slot ⊆ s := by
    intro k hk
    obtain ⟨⟨p,i⟩,mem,rfl⟩ := mem_image.mp hk
    obtain ⟨hp,hi⟩ := mem_product.mp mem
    have a : i < 4 := mem_range.mp hi
    dsimp only [slot]
    apply h.covers _ (by omega)
    have same : (⟨(4*p.val+i)/4,by omega⟩ : Fin m) = p := Fin.ext (show (4*p.val+i)/4 = p.val by omega)
    rw [same]
    exact hp
  calc
    4*J.card = D.card := by simp [D,Nat.mul_comm]
    _ = (D.image slot).card := (card_image_of_injOn inj).symm
    _ ≤ s.card := card_le_card covered

/-- A fixed output mask suffices for the support hypothesis. -/
theorem keeps_of_output (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m))
    (s : Finset ℕ)
    (stable : ∀ H : Instance (Fin n) (Fin m),
      (∀ i ∈ s, (GMP.encode G).2[i]? = (GMP.encode H).2[i]?) → H.Feasible J) :
    Keeps G J s := by
  intro b good same
  exact stable (graph good) (by rw [roundtrip good]; exact same)

variable {p : GraphicCode}

/-- Only feasibility is needed, at the fixed input dimensions. -/
theorem selected_loads
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (safe : ∀ H : Instance (Fin n) (Fin m),
      H.Feasible (GMP.decode m (p.eval (GMP.encode H)).1))
    (G : Instance (Fin n) (Fin m)) :
    4*(GMP.decode m (p.eval (GMP.encode G)).1).card ≤
      (p.eval (GMP.encode G)).2.count .load := by
  obtain ⟨s,paid,_,same⟩ := endpoint typed n (GMP.encode G).2
  refine le_trans (Keeps.card (keeps_of_output G _ s ?_)) paid
  intro H cells
  have sz := (encode_valid G).1.trans (encode_valid H).1.symm
  have eq : p.eval (GMP.encode G) = p.eval (GMP.encode H) :=
    same _ sz cells
  rw [eq]
  exact safe H

theorem selected_exec
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (safe : ∀ H : Instance (Fin n) (Fin m),
      H.Feasible (GMP.decode m (p.eval (GMP.encode H)).1))
    (G : Instance (Fin n) (Fin m)) {z : Log (Array Bool)}
    (run : p.Executes (GMP.encode G) z) :
    4*(GMP.decode m z.1).card ≤ z.2.count .load := by
  rw [← (p.executes_iff _ _).mp run]
  exact selected_loads typed safe G

end GMP.Execution.Locality

