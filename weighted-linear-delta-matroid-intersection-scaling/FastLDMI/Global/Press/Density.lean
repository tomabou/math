import FastLDMI.Global.Press.Map

/-! # Exact sparse bounds for the augmented interval output -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

def CoversAll (S : Finset ℕ) (V : Type) [Fintype V] :=
  1 ∈ S ∧ ∀ L ≤ Fintype.card V, (∃ i : ℕ, L = 2^i) → L ∈ S

include c in
theorem count (D : Layout V U) (η : V → K) (l : ℤ) (δ : Bool) (L : ℕ) :
    ((stage D k s q a l m η δ).bands.filter fun w => w.bucket == L).length ≤ (γ+150)*L := by
  have h := c.count L
  change ((extra D a l η δ :: m.bands.map (extend D δ)).filter
    fun w => w.bucket == L).length ≤ _
  rw [List.filter_cons,List.filter_map]
  split
  · rename_i g
    have e : L = 1 := (show 1 = L from beq_iff_eq.mp g).symm
    subst L
    rw [List.length_cons,List.length_map]
    exact Nat.le_trans (Nat.succ_le_succ h) (by omega)
  rw [List.length_map]
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

include d c in
theorem depth (b : i ∉ m.special) :
    let t := stage D k s q a l m η δ
    (t.bands.filter fun w => t.belongs w (D.live i)).length ≤ γ+150 := by
  intro t
  have u (w : Heavy.Band V K) :
      t.belongs (extend D δ w) (D.live i) = w.contains s q i := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Stage.belongs,Heavy.Band.contains,decide_eq_true_eq] using
      (covers (i:=i) (k:=k) (s:=s) (q:=q) (a:=a) (l:=l) (η:=η) (δ:=δ) (w:=w) d)
  have g : ((m.bands.map (extend D δ)).filter fun w => t.belongs w (D.live i)).length ≤ γ := by
    rw [List.filter_map,List.length_map]
    simp only [Function.comp_def,u]
    exact c.depth i b
  change ((extra D a l η δ :: m.bands.map (extend D δ)).filter
    fun w => t.belongs w (D.live i)).length ≤ γ+150
  rw [List.filter_cons]
  split
  · rw [List.length_cons]; omega
  omega

include d o in
theorem stage_direct (b : ∀ r ∈ D.keys m, x r = y r)
    (w : Heavy.Band U K) (g : w ∈ extra D a l η δ :: m.bands.map (extend D δ)) :
    (core D k m η δ x).val.2 w.key = (core D k m η δ y).val.2 w.key := by
  simp only [core_val]
  rcases List.mem_cons.mp g with rfl|p
  · exact (direct (δ:=δ) d o k o.blank b).1
  obtain ⟨u,f,rfl⟩ := List.mem_map.mp p
  exact (direct (δ:=δ) d o k o.blank b).2 u f

end
end FastLDMI.Global.Press
