import NR53.ReelBasic

/-! Sparse maps with a common default outside the addresses of the typed domain. The embedding and its inverse occur only in the proof. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

section

open Classical in
def encode (e : V → ℕ) (y : Y) (f : V → Y) (j : ℕ) : Y :=
  if h : ∃ v, e v = j then f h.choose else y

theorem lookup {e : V → ℕ} (h : Function.Injective e) (y : Y) (f : V → Y) (i : V) :
    encode e y f (e i) = f i := by
  have p : ∃ v, e v = e i := ⟨i,rfl⟩
  rw [encode,dite_eq_left p,h p.choose_spec]

theorem write {e : V → ℕ} [DecidableEq V] (h : Function.Injective e)
    (y : Y) (f : V → Y) (i : V) (b : Y) :
    encode e y (Function.update f i b) = store (encode e y f) (e i) b := by
  funext j
  by_cases m : j = e i
  · rw [m,lookup h,Function.update_self];simp
  rw [store_other _ _ m]
  unfold encode
  split
  · rename_i s
    rw [Function.update_of_ne (show s.choose ≠ i by
      intro he;exact m (s.choose_spec.symm.trans (congrArg _ he)))]
  · rfl

@[simp] theorem const (e : V → ℕ) (y : Y) : encode e y (fun _ => y) = fun _ => y := by
  funext i
  unfold encode;split <;> rfl

end

/-! Direct addressing of ordered pairs by two successive array accesses. The canonical default also applies outside the mathematical domain. -/
section
variable {b : V → ℕ} {z : X} {a : V × V → X}

def encode2 (b : V → ℕ) (z : X) (a : V × V → X) : Mem (Mem X) :=
  encode b (fun _ => z) (fun i => encode b z (fun j => a (i,j)))

theorem lookup2 (h : Function.Injective b) (i j : V) :
    encode2 b z a (b i) (b j) = a (i,j) := by
  rw [encode2,lookup h,lookup h]

@[simp] theorem const2 (b : V → ℕ) (z : X) :
    encode2 b z (fun _ => z) = fun _ _ => z := by
  simp [encode2]

def store2 (m : Mem (Mem X)) (i j : ℕ) (x : X) :=
  store m i (store (m i) j x)

theorem write2 [DecidableEq V] (h : Function.Injective b) (i j : V) (x : X) :
    encode2 b z (Function.update a (i,j) x) = store2 (encode2 b z a) (b i) (b j) x := by
  let f := fun v => encode b z (fun u => a (v,u))
  have e : (fun v => encode b z (fun u => Function.update a (i,j) x (v,u))) =
      Function.update f i (encode b z (Function.update (fun u => a (i,u)) j x)) := by
    funext v
    by_cases w : v = i
    · subst v
      rw [Function.update_self]
      congr 1
      funext u
      by_cases g : u = j <;> simp [g]
    · simp [w,f]
  unfold encode2 store2
  rw [e,write h,write h,lookup h]

theorem fixed_store2 {m : Y → Mem (Mem X)} {i j : Y → ℕ} {x : Y → X}
    (a : Fixed F m) (b : Fixed F i) (c : Fixed F j) (d : Fixed F x) :
    Fixed F (fun v => store2 (m v) (i v) (j v) (x v)) :=
  a.put b ((a.get b).put c d)

end

end NR53.Reel
