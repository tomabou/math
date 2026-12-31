import NR53.ReelMeter
import NR53.ReelMapPaid

/-! Concatenating lists with a paid producer at each index. Output length, plus one guard per inner list, pays for every copy. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

variable {C : I → Type} {e' : ∀ i, C i → Y} {y : Y}
    {m : ∀ i, D i → List (C i)}

def pushed (m : ∀ i, D i → List (C i)) (i : I) (u : List (D i)) :=
  u.length + (u.flatMap (m i)).length

def segment (m : ∀ i, D i → List (C i)) (j : Member l) : ℝ :=
  ((m j.1 j.2.val).length:ℝ)+1

theorem flat (h : Budget T) (k : ℕ)
    (cap : ∀ i, ((l i).length:ℝ) + ((l i).flatMap (m i)).length ≤ k*T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => y))
    (act : Paid F (fun j : Member l => (a j.1,f j.1 j.2.val))
      (fun j => image y (e' j.1) (m j.1 j.2.val)) (segment m)) :
    Paid F a (fun i => image y (e' i) ((l i).flatMap (m i))) T := by
  let s := fun i (u : List (D i)) => image y (e' i) (u.flatMap (m i))
  let v := fun j : Place l => (⟨j.1,current j,current_mem j⟩ : Member l)
  have eq (j : Place l) : spent (pushed m) j = segment m (v j) := by
    simp only [spent,pushed,segment,v,List.length_cons,List.flatMap_cons,List.length_append]
    push_cast
    ring
  have low : Budget (spent (l := l) (pushed m)) := by
    intro j
    rw [eq,segment]
    simp
  refine metered (l := l) (r := s) h (pushed m) low k ?_ data
    (((fixed_nil zero).paid _ h).congr (fun _ => by simp [s])) ?_
  · simpa only [pushed,Nat.cast_add] using cap
  let arg := fun j : Place l => (a j.1,f j.1 (current j),s j.1 (back j))
  let p := Paid.input (F := F) (a := arg) (T := spent (pushed m))
  have u := (p.fst.pair p.snd.fst).seq ((act.pull v).mono fun j => (eq j).ge)
  apply ((u.pair p.snd.snd).seq (paid_concat _ _ low ?_)).congr
  · intro j
    simp only [arg,v,s,List.flatMap_cons,concat_eq]
  · intro j
    rw [eq]
    exact le_add_of_nonneg_right zero_le_one

end NR53.Reel
