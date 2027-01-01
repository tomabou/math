import FastLDMI.Former.Assemble
import FastLDMI.Pulse.Sum

/-! # Nonuniform accounting of successive instructions -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K A : Type} {k n H : ℕ}

theorem variable_loop (x : A) (p : Fin k → A → Pulse A) (f : Fin k → ℕ)
    (v : ∀ i a, (p i a).time ≤ f i) {t : ℕ} (h : t ≤ k) :
    (steps x p t h).time ≤ 3 + t*9 + Adapt.firstSum f t := by
  induction t with
  | zero => rw [Adapt.first_zero]; exact le_rfl
  | succ t ih =>
    rw [steps,Nat.succ_mul,Adapt.first_succ f (⟨t,h⟩ : Fin k)]
    simp only [bind_time,ref_time,ref_val,plus]
    have a := ih (Nat.le_of_succ_le h)
    have b := v ⟨t,h⟩ (steps x p t (Nat.le_of_succ_le h)).val
    omega

theorem variable_all (x : A) (p : Fin k → A → Pulse A) (f : Fin k → ℕ)
    (v : ∀ i a, (p i a).time ≤ f i) :
    (steps x p k le_rfl).time ≤ 3 + k*9 + ∑ i, f i := by
  simpa only [Adapt.firstSum,Fin.isLt,if_true] using variable_loop x p f v le_rfl

variable [DecidableEq V] {s : Fin k → Event V K} {e : V ≃ Fin n}

def catalog (d : Axis V) (s : Fin k → Event V K) :=
  tab (slots k) fun i => do
    let y ← read s i
    let c ← ref y.scope
    collect d c

theorem catalog_time (d : Axis V) (s : Fin k → Event V K) :
    (catalog d s).time ≤ 4+k*(13+d.len*27) := by
  refine (tab_le (slots k) (n:=9+d.len*27) ?_).trans (by rw [slots_len]; linarith)
  intro i
  simp only [bind_time,Pulse.read,ref_time,ref_val]
  have := collect_le d (s i).scope
  omega

structure Catalog (s : Fin k → Event V K) (a : Fin k → List V) : Prop where
  unique : ∀ i, (a i).Nodup
  exact : ∀ i, (a i).toFinset = (s i).scope

theorem catalog_val (d : Axis V) (s : Fin k → Event V K) :
    Catalog s (catalog d s).val := by
  simp only [catalog,tab_val,bind_val,Pulse.read,ref_val,collect_val]
  refine ⟨fun _ => d.nodup.filter _,?_⟩
  intro i; ext j; simp [d.contains]

theorem Catalog.length {a : Fin k → List V} (b : Catalog s a) (i : Fin k) :
    (a i).length = (s i).scope.card := by
  rw [← b.exact,List.toFinset_card_of_nodup (b.unique i)]

def amount (s : Fin k → Event V K) (i j : Fin k) :=
  if (s j).hub ∈ (s i).scope then (s j).scope.card else 0

theorem volume (h : (limits e s).Bounded H) :
    (∑ i, ∑ j, amount s i j) ≤ n*H^2 := by
  have u (j : Fin k) : ∑ i, amount s i j ≤ H*(s j).scope.card := by
    have p := Nat.mul_le_mul_right (s j).scope.card (h (e (s j).hub))
    simpa [MM.Schur.mask,amount,← sum_filter] using p
  have v (j : Fin k) : (s j).scope.card = (MM.Schur.mask (limits e s j)).card := by
    have l : (MM.Schur.mask (limits e s j)).image e.symm = (s j).scope := by
      ext a
      constructor
      · intro t; obtain ⟨x,hx,rfl⟩ := mem_image.mp t; simpa using hx
      intro t; exact mem_image.mpr ⟨e a,by simpa using t,e.symm_apply_apply a⟩
    rw [← l,card_image_of_injective _ e.symm.injective]
  rw [sum_comm]
  refine (sum_le_sum fun j _ => u j).trans ?_
  simp only [v,← mul_sum]
  exact (Nat.mul_le_mul_left H (Adapt.sum_sizes h)).trans (le_of_eq (by ring))

end
end FastLDMI.Former
