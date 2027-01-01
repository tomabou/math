import FastLDMI.Window.Reporter.Last

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
def left (C : Finset V) : Finset (H V) := C.map Function.Embedding.inl

@[simp] theorem on_left : (inl i : H V) ∈ left C ↔ i ∈ C := by simp [left]

@[simp] theorem on_right : (inr i : H V) ∉ left C := by simp [left]

theorem member : α ∈ left C ↔ ∃ i ∈ C, α = inl i := by
  cases α <;> simp

structure Lists (C E : Finset V) (w l : List (H V)) : Prop where
  major : ∀ i, i ∈ w ↔ i ∈ left E
  all : ∀ i, i ∈ w ++ l ↔ i ∈ left C
  clear : (w++l).Nodup
  light : l.length = (C \ E).card

def check (flag : Bool) (m σ : V → V) (h k : V) : H V → Result Bool
  | inl i => ⟨decide (m i = h ∧ decide (σ i = k) = flag),steps [
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.jump,.read,.jump,.write]⟩
  | inr _ => ⟨false,steps [.read,.jump,.write]⟩

theorem check_cost (flag : Bool) (m σ : V → V) (h k : V) (i : H V) :
    (check flag m σ h k i).cost ≤ 15 := by cases i <;> exact Nat.le_of_ble_eq_true rfl

def partition (v : Axis (H V)) (m σ : V → V) (h k : V) :=
  let w := Session.Add.choose (check true m σ h k) v.indices
  let l := Session.Add.choose (check false m σ h k) v.indices
  (⟨(w.value,l.value),w.cost+l.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ :
      Result (List (H V) × List (H V)))

theorem partition_ok (v : Axis (H V)) (p : family σ k ⊆ family m h) :
    let a := partition v m σ h k
    Lists (family m h) (family σ k) a.value.1 a.value.2 ∧ a.cost ≤ 26+48*v.len := by
  obtain ⟨w,t,_,d⟩ := Session.Add.choose_ok v (left (family σ k)) (check true m σ h k)
    (by
      rintro (i|i)
      · simp [check,family_mem]
        exact fun a => family_mem.mp (p (family_mem.mpr a))
      simp [check]) (check_cost _ _ _ _ _)
  obtain ⟨l,r,j,e⟩ := Session.Add.choose_ok v (left (family m h \ family σ k)) (check false m σ h k)
    (by rintro (i|i) <;> simp [check,family_mem]) (check_cost _ _ _ _ _)
  refine ⟨⟨w,?_,List.nodup_append.mpr ⟨t,r,?_⟩,by simpa [left] using j⟩,?_⟩
  · intro i
    simp only [partition,List.mem_append,w,l]
    cases i with
    | inl i =>
      simp only [on_left,mem_sdiff]
      exact ⟨fun a => a.elim (fun b => p b) And.left,fun b => or_iff_not_imp_left.mpr fun u => ⟨b,u⟩⟩
    | inr i => simp
  · intro i a j b h
    subst j
    have u := (w i).mp a
    have y := (l i).mp b
    cases i with
    | inl i => exact (mem_sdiff.mp (on_left.mp y)).2 (on_left.mp u)
    | inr i => exact on_right u
  simp only [partition,steps,List.length_cons,List.length_nil]
  omega

end Reporter

end
end FastLDMI.Gliding
