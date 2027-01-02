import NR53.ReelFold

/-! Transforming and filtering typed sequences using only the codes of the corresponding items. -/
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

theorem filterMap {m : ∀ i, D i → Option (C i)} {ok : Z × X → Bool} {v : Z × X → Y}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => y)) (test : Fixed F ok) (act : Fixed F v)
    (spec : ∀ i p, p ∈ l i →
      (m i p).map (e' i) = if ok (a i,f i p) then some (v (a i,f i p)) else none) :
    Paid F a (fun i => image y (e' i) ((l i).filterMap (m i))) T := by
  apply linear (r := fun i u => image y (e' i) (u.filterMap (m i))) h cap data
    (((fixed_nil zero).paid _ h).congr (fun _ => by simp))
  let z := Fixed.var (F := F) (X := Z × X × Data Y)
  let p := z.fst.pair z.snd.fst
  apply (((p.seq test).branch (fixed_push (p.seq act) z.snd.snd) z.snd.snd).paid _
    (fun _ => le_rfl)).congr
  intro j
  have e := spec j.1 (current j) (current_mem j)
  rw [List.filterMap_cons]
  cases hm : m j.1 (current j) <;> cases b : ok (a j.1,f j.1 (current j)) <;>
    simp [hm,b] at e ⊢
  rw [image_cons,e]

theorem map {m : ∀ i, D i → C i} {v : Z × X → Y}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => y)) (act : Fixed F v)
    (spec : ∀ i p, p ∈ l i → e' i (m i p) = v (a i,f i p)) :
    Paid F a (fun i => image y (e' i) ((l i).map (m i))) T := by
  apply linear (r := fun i u => image y (e' i) (u.map (m i))) h cap data
    (((fixed_nil zero).paid _ h).congr (fun _ => by simp))
  let z := Fixed.var (F := F) (X := Z × X × Data Y)
  apply ((fixed_push ((z.fst.pair z.snd.fst).seq act) z.snd.snd).paid _
    (fun _ => le_rfl)).congr
  intro j
  rw [List.map_cons,image_cons,spec _ _ (current_mem j)]

end NR53.Reel
