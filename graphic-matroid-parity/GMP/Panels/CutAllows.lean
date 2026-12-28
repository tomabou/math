import GMP.Panels.CutCalendar

/-!
# The restrictions imposed by a list of proper descendants
-/

namespace GMP.Panels.Cuts

open Ancestry

def Covers (F : Forest) (i x : ℕ) := Within (F.node i) x

instance (F : Forest) (i x : ℕ) : Decidable (Covers F i x) := by
  unfold Covers; infer_instance

def eligible (F : Forest) (x : ℕ) (ks : List ℕ) :=
  ks.filter fun i => decide (Covers F i x)

def Allows (F : Forest) (ks : List ℕ) (x y : ℕ) :=
  ∀ i ∈ ks, Covers F i y → Covers F i x

def Tightened (F : Forest) (a b : Links) (x : ℕ) (ks : List ℕ) : Prop :=
  ∀ y, y < F.limit → (Live b y ↔ Live a y ∧ Allows F ks x y)

def Inside (F : Forest) (i j : ℕ) := ∀ x, Covers F i x → Covers F j x
def Chain (F : Forest) (ks : List ℕ) := ks.Pairwise (Inside F)
def Proper (F : Forest) (ks : List ℕ) := ∀ i ∈ ks, F.proper i

variable {F : Forest} {a b c : Links} {x y z i : ℕ} {xs ys : List ℕ}

theorem mem_eligible : i ∈ eligible F x xs ↔ i ∈ xs ∧ Covers F i x := by
  simp [eligible]

theorem eligible_yes (ok : Covers F i x) :
    eligible F x (i::xs) = i :: eligible F x xs := by simp [eligible,ok]

theorem eligible_no (off : ¬ Covers F i x) :
    eligible F x (i::xs) = eligible F x xs := by simp [eligible,off]

theorem allows_cons : Allows F (i::xs) x y ↔ (Covers F i y → Covers F i x) ∧ Allows F xs x y := by
  simp [Allows]

theorem allows_append : Allows F (xs++ys) x y ↔ Allows F xs x y ∧ Allows F ys x y := by
  simp only [Allows,List.forall_mem_append]

theorem Allows.persist (h : Allows F xs x y) (k : Allows F (eligible F x xs) z y) :
    Allows F xs z y := fun i hi m => k i (mem_eligible.mpr ⟨hi,h _ hi m⟩) m

theorem Tightened.nil (F : Forest) (a : Links) (x : ℕ) : Tightened F a a x [] := by
  simp [Tightened,Allows]

theorem Tightened.only (h : Tightened F a b x xs) (ok : Covers F i x) :
    Tightened F a b x (i::xs) := by
  intro y hy
  rw [h y hy,allows_cons]
  simp [ok]

theorem Tightened.cons (h : Hidden a b (F.node i).start (F.node i).stop)
    (k : Tightened F b c x xs) (size : a.size = F.limit) (off : ¬ Covers F i x) :
    Tightened F a c x (i::xs) := by
  intro y hy
  rw [k y hy,h.2 _ (hy.trans_eq size.symm),allows_cons]
  change (Live a y ∧ ¬ Covers F i y) ∧ _ ↔ _
  simp [and_assoc,off]

theorem Tightened.append (l : Tightened F a b x xs) (r : Tightened F b c x ys) :
    Tightened F a c x (xs++ys) := by
  intro y hy
  rw [r y hy,l y hy,allows_append,and_assoc]

theorem Chain.stays (h : Chain F (i::xs)) (on : Covers F i x) :
    eligible F x (i::xs) = i::xs ∧ ∀ a, Tightened F a a x (i::xs) := by
  have all (j : ℕ) (hj : j ∈ i::xs) : Covers F j x := by
    rcases List.mem_cons.mp hj with rfl|m
    · exact on
    · exact (List.pairwise_cons.mp h).1 j m x on
  refine ⟨List.filter_eq_self.mpr (fun j hj => decide_eq_true (all j hj)),?_⟩
  intro a y _
  exact ⟨fun k => ⟨k,fun j m _ => all _ m⟩,And.left⟩

end GMP.Panels.Cuts
