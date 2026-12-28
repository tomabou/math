import GMP.Panels.Decoder.Stroke

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


def address (e : Event p) := 2*e.1.val + e.2.toNat

@[simp] theorem address_lo (x : Fin p) : address (x,false) = 2*x.val := by simp [address]
@[simp] theorem address_hi (x : Fin p) : address (x,true) = 2*x.val+1 := by simp [address]
@[simp] theorem address_div (e : Event p) : address e / 2 = e.1.val := by
  rcases e with ⟨x,_|_⟩ <;> simp
  omega
@[simp] theorem address_mod (e : Event p) : address e % 2 = e.2.toNat := by
  rcases e with ⟨x,_|_⟩ <;> simp

theorem address_lt (e : Event p) : address e < 2*p := by
  have := address_div e
  omega

theorem address_inj : Function.Injective (address (p:=p)) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ eq <;> simp at eq ⊢ <;> omega

def number (e : Event p) : Fin (2*p) := ⟨address e,address_lt e⟩

theorem number_bijective : Function.Bijective (number (p:=p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ eq => address_inj (congrArg Fin.val eq),by simp [Event,mul_comm]⟩

noncomputable def labels (p : ℕ) : Fin (2*p) ≃ Event p :=
  (Equiv.ofBijective number number_bijective).symm

@[simp] theorem labels_number (e : Event p) : labels p (number e) = e :=
  (labels p).apply_symm_apply _

@[simp] theorem address_labels (i : Fin (2*p)) : address (labels p i) = i.val :=
  congrArg Fin.val ((labels p).symm_apply_apply i)

theorem exists_address {k : ℕ} (h : k < 2*p) : ∃ e : Event p, address e = k :=
  ⟨labels p ⟨k,h⟩,address_labels _⟩

end GMP.Panels.Decoder
